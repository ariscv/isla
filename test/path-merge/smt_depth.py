"""在交付路径的原始 SMT-LIB 项上计算 ITE 层数。"""

from dataclasses import dataclass
import re


TOKEN = re.compile(r';[^\n]*|"(?:""|[^"])*"|\|[^|]*\||[()]|[^\s();"|]+')
OBSERVATION = re.compile(r"k![0-9]+")


def forms(text):
    stack = []
    for match in TOKEN.finditer(text):
        token = match[0]
        if token.startswith(";"):
            continue
        if token == "(":
            if not stack:
                start = match.start()
            stack.append([])
            continue
        if token == ")":
            assert stack, "SMT-LIB 项多出右括号"
            token = tuple(stack.pop())
        elif not stack:
            start = match.start()
        if stack:
            stack[-1].append(token)
        else:
            yield token, start, match.end()
    assert not stack, "SMT-LIB 项缺少右括号"


@dataclass
class Binding:
    body: str | tuple
    scope: dict
    depth: int | None = None
    active: bool = False


class IteDepth:
    def __init__(self, smtlib, observed_terms=()):
        self.smtlib = smtlib
        self.definitions = {}
        aliases = {term for term in observed_terms if OBSERVATION.fullmatch(term)}
        for command, start, end in forms(smtlib):
            if command[0] == "define-const" or (command[0] == "define-fun" and command[2] == ()):
                self.definitions[command[1]] = command[-1], start, end
            elif command[0] == "assert" and aliases:
                # property 为观测值分配新常量并附上等式。其他断言属于交付守卫的约束。
                body = command[1]
                bindings = []
                while isinstance(body, tuple) and body[0] == "let":
                    _, scoped, body = body
                    bindings.append(scoped)
                if (isinstance(body, tuple) and len(body) == 3 and body[0] == "="
                        and isinstance(body[1], str) and body[1] in aliases):
                    _, name, value = body
                    assert name not in self.definitions, f"观测别名 {name} 有多条定义"
                    for scoped in reversed(bindings):
                        value = ("let", scoped, value)
                    self.definitions[name] = value, start, end

    def measure(self, term):
        (expression, _, _), = forms(term)
        globals_used = {}
        pending = [("term", (expression, {}))]
        depths = []
        while pending:
            action, data = pending.pop()
            if action == "maximum":
                start, extra = data
                depths[start:] = [extra + max(depths[start:], default=0)]
                continue
            if action == "remember":
                data.depth = depths[-1]
                continue

            expression, scope = data
            if isinstance(expression, str):
                binding = scope.get(expression)
                if binding is None and expression in self.definitions:
                    if expression not in globals_used:
                        body, _, _ = self.definitions[expression]
                        globals_used[expression] = Binding(body, {})
                    binding = globals_used[expression]
                if binding is None:
                    depths.append(0)
                elif binding.depth is not None:
                    depths.append(binding.depth)
                else:
                    assert not binding.active, f"SMT-LIB 绑定 {expression} 形成循环"
                    binding.active = True
                    pending.append(("remember", binding))
                    pending.append(("term", (binding.body, binding.scope)))
                continue

            operator, *arguments = expression
            if operator in ("_", "as"):
                depths.append(0)
            elif operator == "let":
                bindings, body = arguments
                # 同一 let 的右侧都使用外层作用域。未引用的绑定不影响层数。
                nested = scope | {name: Binding(value, scope) for name, value in bindings}
                pending.append(("term", (body, nested)))
            else:
                if operator == "!":
                    arguments = arguments[:1]
                pending.append(("maximum", (len(depths), int(operator == "ite"))))
                pending.extend(("term", (argument, scope)) for argument in reversed(arguments))

        depth, = depths
        return depth, globals_used.keys()

    def describe(self, term, definitions):
        spans = sorted(self.definitions[name][1:] for name in definitions)
        return "\n".join([*(self.smtlib[start:end] for start, end in spans), term])
