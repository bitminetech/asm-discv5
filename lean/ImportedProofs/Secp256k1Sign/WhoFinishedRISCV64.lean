import ImportedProofs.Secp256k1Sign.WhoJourneyPairRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {K : HandshakePlan}

open Discv5.RecordChange.RISCV64 (WrapperReturnABI exitState)

structure ReturnSite where
  cpu : CPU
  machine : RegisterMachine
  tick : Nat

noncomputable def ReplyStates.site (w : ReplyStates) (r : Runtime layout ordinary) : ReturnSite :=
  let v := w.sequence
  let f := v.message.wire
  let sent := f.delivery
  let body := projection layout v.message.returned (invoke r .message .message v.atMessage)
  let enc := projection layout f.encoded (encoderEntry r.link r.initial body)
  let resend := stampCPU r enc sent.queued sent.copied
  ⟨scanEnd r resend sent.scanned,sent.scanned,158⟩

noncomputable def KdfStates.after (w : KdfStates) (r : Runtime layout ordinary)
    (K : HandshakePlan) (s : CPU) :=
  derivedTest.step (projection layout w.out
    (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second)))

noncomputable def AuthStates.afterCheck (w : AuthStates) (r : Runtime layout ordinary) (s : CPU) :=
  signedTest.step (projection layout w.out (invoke r .sign .sign s))

noncomputable def Journey.returnSite (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) : ReturnSite :=
  match z with
  | .idle w => ⟨decisionState r i w.found,w.tested,nextTick i⟩
  | .answer _ w none => ⟨failedState r.initial w.out.1,w.last,38⟩
  | .answer _ w (some (_,a,none)) =>
    ⟨a.after r K (testedKey r.initial w.out.1),a.tested,60⟩
  | .answer _ w (some (_,a,some (_,b,none))) =>
    ⟨b.afterCheck r (a.after r K (testedKey r.initial w.out.1)),b.tested,70⟩
  | .answer _ _ (some (_,_,some (_,_,some (_,v)))) => v.site r

noncomputable def Journey.out (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) :=
  exitState (z.returnSite r K i).cpu

structure Finished (r : Runtime layout ordinary) (i : Input) (code : Addr → Prop) (w : ReturnSite) : Prop where
  correct : ReturnedBytes i code (exitState w.cpu)
  abi : WrapperReturnABI r.initial (exitState w.cpu)
  ran : ∃ n, r.localRun w.tick w.machine w.cpu .exit n ∧ Running r n (exitState w.cpu)

theorem ReplyRun.final {R : ReplyPlan} {v : ReplyStates}
    (h : ReplyRun r R i j pt keys sig code s m v) : Finished r i code (v.site r) := by
  have sent := h.rest.rest.rest.rest.message.finish.delivered
  exact ⟨sent.result.bytes sent.rights rfl,sent.result.abi,sent.result.native⟩

private theorem Finished.plain {u : CPU} {z : RegisterMachine} {tick : Nat}
    (correct : Correct i (scanLoan i.layout code) (exitState u).mem)
    (abi : WrapperReturnABI r.initial (exitState u))
    (steps : r.localRun tick z u .exit n) (done : Running r n (exitState u)) :
    Finished r i code ⟨u,z,tick⟩ :=
  ⟨⟨(exitState u).mem,correct,fun _ _ => rfl⟩,abi,n,steps,done⟩

private theorem Stopped.finished {tick : Nat} {route : Route}
    (h : Stopped r tick i route s m n) :
    Finished r i code ⟨s,m,tick⟩ :=
  Finished.plain (h.correct _) h.abi h.executed h.done

private theorem Invalid.finished {out : CPU × RegisterMachine}
    (h : Invalid r i out m n) :
    Finished r i code ⟨failedState r.initial out.1,m,38⟩ :=
  Finished.plain (h.correct _) h.abi h.path h.done

theorem Resources.finished (h : Resources r K i code) {z : Journey}
    (run : Performed r K i code z) :
    Finished r i code (z.returnSite r K i) := by
  cases z with
  | idle w =>
    have endRun := run.1
    obtain ⟨correct,abi,_⟩ := endRun.result (code := scanLoan i.layout code) h.opening
    simp only [Journey.returnSite]
    exact Finished.plain (u := decisionState r i w.found) correct abi endRun.steps endRun.final
  | answer j w out =>
    change AnswerRun r K i j code w out at run
    have key := run.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · obtain ⟨_,bad⟩ := key
      simp only [Journey.returnSite]
      exact bad.finished
    · obtain ⟨_,bad⟩ := key.rest.outcome
      simp only [Journey.returnSite,KdfStates.after]
      exact bad.finished
    · obtain ⟨_,bad⟩ := key.rest.outcome.rest.outcome
      simp only [Journey.returnSite,KdfStates.after,AuthStates.afterCheck]
      exact bad.finished
    · simp only [Journey.returnSite]
      exact key.rest.outcome.rest.outcome.final

end Discv5.OnWhoareyou.RISCV64
