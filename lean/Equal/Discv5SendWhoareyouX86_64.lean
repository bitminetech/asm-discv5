import Requirements.Discv5SendWhoareyouX86_64

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Discv5.Reseed.X86_64 (wrapperAccesses)

private theorem Decoder.noEffects {d : Decoder} {s : Cpu} {op : Instr} {event : AccessEvent}
    (seen : d.observe s op = some event) :
    (∀ x, ¬event.releases x) ∧ (∀ x, ¬event.changesProtection x) := by
  have scalar {data : List Crypto.ARM64.Imported.DataAccess} (h : ReportedAccess s.rip op data = event) :
      (∀ x, ¬event.releases x) ∧ (∀ x, ¬event.changesProtection x) :=
    h ▸ ⟨fun _ hit => hit, fun _ hit => hit⟩
  cases d with
  | caller =>
    unfold Decoder.observe at seen
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp seen
    exact scalar h
  | mask _ =>
    unfold Decoder.observe at seen
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp seen
    exact scalar h
  | body _ => exact scalar (Option.some.inj seen)
  | copy => exact (Option.some.inj seen) ▸ ⟨fun _ hit => hit, fun _ hit => hit⟩
  | zero => exact (Option.some.inj seen) ▸ ⟨fun _ hit => hit, fun _ hit => hit⟩

private theorem NativeRun.noEffects {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s out : Cpu} {trace : List NativeEvent} (run : NativeRun p env stop tick s trace out) :
    ∀ e ∈ trace, (∀ x, ¬e.accesses.releases x) ∧ (∀ x, ¬e.accesses.changesProtection x) := by
  induction run with
  | nil => simp
  | step _ _ _ seen _ _ _ _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | found
    · exact Decoder.noEffects seen
    · exact ih e found

theorem checked : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p a actual s out c trace links entry run
    exact run.reference entry links
  · intro p a actual s out c trace links entry run
    exact run.abi entry links
  · intro p a actual s c links entry env out trace run
    exact ⟨run.1.ownership, fun e hit tick state =>
      borrow_accesses_race_free _ _ _ (run.1.ownership e hit) (env.permitted tick state)⟩
  · intro p a actual s c links entry
    exact Serial.terminates entry links
  · intro p a actual s serial c trace links entry alone env
    obtain ⟨out, observed, together, _, _, _, _⟩ := entry.complete links env
    obtain ⟨log, registers, held, result⟩ := entry.concurrent links alone together
    exact ⟨out, observed, together, log, registers, held, result,
      fun _ _ other => other.1.unique links together.1 other.2 together.2⟩
  · intro p a b actual s t u v c d xs ys links le re pub left right
    exact le.public_trace re links pub left right
  · intro p a actual s out c trace links entry run
    exact ⟨run.reference entry links, run.disclosure⟩
  · intro charge p a b actual s t u v c d xs ys links le re pub left right
    exact congrArg (fun trace => (trace.map charge).sum) (le.public_trace re links pub left right)
  · intro p a actual s out c trace links entry run
    exact ⟨run.effects entry links, run.1.noEffects⟩

end Discv5.SendWhoareyou.X86_64

namespace X86_64

theorem discv5_send_whoareyou.equal :
    Discv5.Baseline.Equal Discv5.SendWhoareyou.X86_64.requirements :=
  Discv5.SendWhoareyou.X86_64.checked

end X86_64
