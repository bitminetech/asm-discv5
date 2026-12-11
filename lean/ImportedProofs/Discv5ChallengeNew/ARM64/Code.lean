import Models.Discv5ChallengeNewARM64

namespace Discv5.ChallengeNew.ARM64

open Arm64

def site (pc : Word) (offset : Nat) : Word := pc + BitVec.ofNat 64 offset

theorem code_length : Image.arm64.length = 63 := by decide

/-- Each wrapper BL reaches the same object-local symbol on all three targets
after applying the eight COFF relocations. -/
theorem branches :
    [14, 18, 25, 29, 37, 46, 49, 55].map (fun n => decode Image.arm64[n]!) =
      [some (.bl (-0x26d8)), some (.bl (-0x26e8)), some (.bl (-0x2434)),
       some (.bl (-0x2714)), some (.bl (-0x2734)), some (.bl (-0x2488)),
       some (.bl (-0x884)), some (.bl (-0x268c))] := by decide +kernel

theorem protocol_address :
    decode Image.arm64[27]! = some (.adr false .x1 (-0x165c)) := by decide +kernel

theorem lookup_branch :
    decode Image.arm64[50]! = some (.cbz .W64 false .x0 8) := by decide +kernel

theorem relative_calls (pc : Word) :
    site pc 56 - 0x26d8#64 = copyBase pc ∧
    site pc 72 - 0x26e8#64 = copyBase pc ∧
    site pc 100 - 0x2434#64 = randomBase pc ∧
    site pc 116 - 0x2714#64 = copyBase pc ∧
    site pc 148 - 0x2734#64 = copyBase pc ∧
    site pc 184 - 0x2488#64 = randomBase pc ∧
    site pc 196 - 0x884#64 = nodeFindBase pc ∧
    site pc 220 - 0x268c#64 = storeBase pc ∧
    site pc 108 - 0x165c#64 = protocolAddress pc := by
  unfold site copyBase randomBase nodeFindBase storeBase protocolAddress
  bv_omega

end Discv5.ChallengeNew.ARM64
