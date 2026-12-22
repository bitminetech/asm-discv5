import ImportedProofs.Secp256k1Sign.WhoReplyScopeRISCV64
import ImportedProofs.Secp256k1Sign.WhoSignBoundsRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z y : RegisterMachine} {s t : CPU} {i : Input} {j : Nat} {idx : Fin 32}
    {xs : List RequestFind.RISCV64.Access} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Addr → Prop}

variable {K : HandshakePlan} {w : Journey}

noncomputable def Journey.localEvents (w : Journey) (r : Runtime layout ordinary)
    (K : HandshakePlan) (i : Input) :=
  match w with
  | .idle v => idleEvents r i v.found
  | .answer _ v out =>
    v.trace.localEvents ++
    match out with
    | none => [wrapperObservations (failedState r.initial v.out.1) (block r.link .exit)]
    | some (_,a,result) =>
      let checked := testedKey r.initial v.out.1
      let derived := a.after r K checked
      a.localEvents r K checked ++
      match result with
      | none => [wrapperObservations derived (block r.link .exit)]
      | some (_,b,response) =>
        let signed := b.afterCheck r derived
        b.localEvents r derived ++
        match response with
        | none => [wrapperObservations signed (block r.link .exit)]
        | some (_,sent) => sent.localEvents r K.auth.reply i signed

theorem Performed.inside (run : Performed r K i code w) :
    InScope layout (w.localEvents r K i) := by
  cases w with
  | idle v => exact run.1.inside
  | answer j v out =>
    change AnswerRun r K i j code v out at run
    have key := run.outcome
    rw [Journey.localEvents.eq_def]
    dsimp only
    refine run.checked.inside.append ?_
    rcases out with _ | ⟨pt,a,result⟩
    · obtain ⟨_,bad⟩ := key
      exact .single (ScheduledLocal.within bad.path)
    refine key.kdf.inside.append ?_
    have derived := key.rest.outcome
    rcases result with _ | ⟨keys,b,response⟩
    · obtain ⟨_,bad⟩ := derived
      exact .single (ScheduledLocal.within bad.executed)
    refine derived.signed.inside.append ?_
    have signed := derived.rest.outcome
    rcases response with _ | ⟨sig,v⟩
    · obtain ⟨_,bad⟩ := signed
      exact .single (ScheduledLocal.within bad.executed)
    exact signed.inside

theorem Resources.effects (h : Resources r K i code) (run : Performed r K i code w) :
    ∃ n, Running r n (w.out r K i) ∧ NativeEffects r.entered n := by
  obtain ⟨n,_,done⟩ := (h.finished run).ran
  exact ⟨n,done,done.effects⟩

end Discv5.OnWhoareyou.RISCV64
