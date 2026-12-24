//! 第一期倒接与认证的黑盒回归。仅使用公开接口与内存中的小型路径。
#[path = "backward_p1/external.rs"]
mod external;
#[path = "backward_p1/fixture.rs"]
mod fixture;
#[path = "backward_p1/memory.rs"]
mod memory;
#[path = "backward_p1/position.rs"]
mod position;
#[path = "backward_p1/prepend.rs"]
mod prepend;
#[path = "backward_p1/search.rs"]
mod search;
