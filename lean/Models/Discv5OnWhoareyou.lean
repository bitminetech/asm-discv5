/-! Instructions immediately following the single ephemeral public-key call.
    Offsets in this file are relative to the start of discv5_on_whoareyou. -/
namespace Discv5.OnWhoareyou

namespace X86_64
def check : Array UInt8 := #[0x48,0x85,0xc0]
def branch : Array UInt8 := #[0x0f,0x85,0xe3,0x01,0x00,0x00]
def gate := check ++ branch
end X86_64

namespace ARM64
def gate : Array UInt8 := #[0x00,0x0e,0x00,0xb5]
end ARM64

namespace RISCV64
def gate : Array UInt8 := #[0x63,0x1a,0x05,0x18]
end RISCV64

end Discv5.OnWhoareyou
