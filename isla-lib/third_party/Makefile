# 两个库分别在 OUT_DIR 的独立目录构建。源文件仅含求解库及 C 接口。
src := $(dir $(abspath $(firstword $(MAKEFILE_LIST))))$(solver)/src
objects := $(notdir $(patsubst %.cpp,%.o,$(wildcard $(src)/*.cpp)) $(patsubst %.c,%.o,$(wildcard $(src)/*.c)))
flags := -O3 -DNDEBUG -fPIC -MMD -MP

lib$(solver).a: $(objects) $(firstword $(MAKEFILE_LIST))
	$(RM) $@
	$(AR) rcs $@ $(objects)

%.o: $(src)/%.cpp $(firstword $(MAKEFILE_LIST))
	$(CXX) $(CXXFLAGS) $(flags) -DNBUILD -std=c++17 -c $< -o $@

%.o: $(src)/%.c $(firstword $(MAKEFILE_LIST))
	$(CC) $(CFLAGS) $(flags) -c $< -o $@

-include $(objects:.o=.d)
