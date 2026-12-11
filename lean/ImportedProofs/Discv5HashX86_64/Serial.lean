import ImportedProofs.Discv5HashX86_64.WrapperReturn

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)

def noPeer (scope : BorrowScope) : Environment scope where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem serial_wrapper {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority) :
    ∃ (prepared childOut out : Cpu) (inst : Instr) (events : List Event),
      Prepared base shaWord keccakWord s prepared n ∧
      DigestStage base sha keccak s prepared childOut n (noPeer (scope s n base sha keccak))
        0 (childState base prepared sha keccak).mem inst events ∧
      WrapperReturn base s out n {childOut with rip := base + 81#64} ∧
      (if selector prepared = 0#64 then
        fetch base childOut = some skipKeccak ∧ X86.step skipKeccak childOut = {childOut with rip := base + 81#64}
      else childOut = {childOut with rip := base + 81#64}) := by
  obtain ⟨prepared, ready⟩ := checked_preparation entry
  let env := noPeer (scope s n base sha keccak)
  let start := (childState base prepared sha keccak).mem
  obtain ⟨inst, childOut, events, stage⟩ := checked_digest_stage entry ready env 0 start (KeepsBorrowed.refl _ _)
  obtain ⟨out, returned, resumed⟩ := checked_return_stage entry stage
  exact ⟨prepared, childOut, out, inst, events, ready, stage, returned, resumed⟩

end Discv5.Hash.X86_64
