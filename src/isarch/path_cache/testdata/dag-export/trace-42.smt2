(declare-datatypes ((|Mode| 0)) (((|Off|) (|On|))))
(declare-const v0 |Mode|)
(define-const v1 Bool (= v0 |On|))
(assert v1)
