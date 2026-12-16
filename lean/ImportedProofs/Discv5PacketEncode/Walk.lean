import ImportedProofs.Discv5PacketEncode.HeaderOrder

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

/-- Each block records the native instructions and, for a call site, the
    child execution. Adjacent blocks share the very same machine state. -/
inductive HeaderRun {σ τ : Type} (fire : HeaderPoint → σ → τ → σ → Prop) :
    List HeaderPoint → σ → List τ → σ → Prop where
  | done {s} : HeaderRun fire [] s [] s
  | step {p ps s t u event events} (first : fire p s event t)
      (tail : HeaderRun fire ps t events u) :
      HeaderRun fire (p :: ps) s (event :: events) u

variable {σ τ : Type} {fire : HeaderPoint → σ → τ → σ → Prop}
    {l : Layout} {i : Input} {a : Authdata}

theorem HeaderRun.length {ps s events t}
    (path : HeaderRun fire ps s events t) : events.length = ps.length := by
  induction path with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem HeaderRun.preserves {ps s events t} {R : σ → σ → Prop}
    (init : ∀ v, R v v)
    (join : ∀ {u v w}, R u v → R v w → R u w)
    (single : ∀ {p u event v}, fire p u event v → R u v)
    (path : HeaderRun fire ps s events t) : R s t := by
  induction path with
  | done => exact init _
  | step first _ ih => exact join (single first) ih

theorem HeaderRoute.execute
    (holds : HeaderPoint → List UInt8 → σ → Prop)
    (advance : ∀ {p xs q ys s}, HeaderStep l i a p xs q ys → holds p xs s →
      ∃ event t, fire p s event t ∧ holds q ys t)
    {p xs ps q ys s} (plan : HeaderRoute l i a p xs ps q ys) (init : holds p xs s) :
    ∃ events t, HeaderRun fire ps s events t ∧ holds q ys t := by
  induction plan generalizing s with
  | done => exact ⟨[],s,.done,init⟩
  | step first _ ih =>
    obtain ⟨e,t,h,ready⟩ := advance first init
    obtain ⟨es,u,k,last⟩ := ih ready
    exact ⟨e :: es,u,.step h k,last⟩

theorem run_header (ok : prepare i = .ok a) (record : i.flag = 2 → l.recordUsed i)
    (holds : HeaderPoint → List UInt8 → σ → Prop)
    (advance : ∀ {p xs q ys s}, HeaderStep l i a p xs q ys → holds p xs s →
      ∃ event t, fire p s event t ∧ holds q ys t)
    {s} (init : holds .iv [] s) :
    ∃ events t, HeaderRun fire (headerOrder i.flag) s events t ∧
      holds .publish (i.iv.toList ++ headerBytes i a) t :=
  (header_route ok record).execute holds advance init

end Discv5.PacketEncode
