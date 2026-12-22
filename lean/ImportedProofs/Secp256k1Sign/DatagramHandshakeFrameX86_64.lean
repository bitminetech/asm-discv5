import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Secp256k1Sign.DatagramCallerReplayX86_64

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.OnDatagram.X86_64 (handshake_keep)
open NodeAdd.X86_64 (Access)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : Cpu} {i : Input} {c : Driver auth l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {p : Address}

/-- A loader for this actual entry with read-only access to the parent byte. -/
def VerifyLoan (k : IDVerify.X86_64.LinkLayout) (s : Cpu) (p : Address) :=
  ∃ base, ∃ x : IDVerify.X86_64.Invocation k base,
    x.cpu = s ∧ x.outer.protected p ∧ ¬x.outer.exclusive p

theorem VerifyLoan.keep {k base} {x : IDVerify.X86_64.Invocation k base} {ys}
    (h : VerifyLoan k s p) (start : x.cpu = s)
    (path : x.Scheduled (MessageDecrypt.X86_64.noPeer x.outer) 0 ys t) :
    t.mem.read p = s.mem.read p := by
  obtain ⟨_,y,entry,held,free⟩ := h
  obtain ⟨u,xs,run⟩ := IDVerify.X86_64.observed_invocation
    (env := MessageDecrypt.X86_64.noPeer y.outer) (tick := 0)
    y.loader.copies y.loader.hashCaller y.loader.hashLoader y.loader.verifyCaller
    y.loader.verifyLoader y.loader.resident y.loader.result
  have step : y.Scheduled (MessageDecrypt.X86_64.noPeer y.outer) 0 xs u :=
    ⟨run,run.first_return y.continuationApart⟩
  have same := (x.same_serial y (start.trans entry.symm) path step).1
  rw [same,← entry]
  exact run.frame p held free

def CallerFree (c : Driver auth l code d b initial) (a : Part Access) (s : Cpu) (p : Address) : Prop :=
  match a with
  | .native _ => ¬localByte l initial p
  | .child .probe => ¬ChallengeFind.X86_64.WriteRegion s p
  | .child .decode => ¬(deployment l initial.rip c.record).scope.exclusive p
  | .child .equal => True
  | .child .node => ¬(NodeFind.X86_64.stack s).Contains p
  | .child .verify => VerifyLoan c.signature s p
  | .child .sender | .child .recipient => ¬(Copy.X86_64.destination s).Contains p
  | .child .derive => ¬(DeriveKeys.X86_64.scope c.derive s).exclusive p
  | .child .openMessage => ¬(MessageDecrypt.X86_64.wrapperStack s).Contains p ∧
      ¬(MessageDecrypt.X86_64.messageBuffer s 1304).Contains p
  | .child .put => ¬(SessionPut.ExpectedX86_64.privateStack s).Contains p ∧
      ¬(SessionPut.ExpectedX86_64.outputSlot s).Contains p
  | .child .add => ∀ r ∈ NodeAdd.X86_64.writeRegions s, ¬r.Contains p
  | .child .dispatch => code p ∧ ¬(HandleMessage.X86_64.stack s).Contains p

theorem caller_byte (env : Entry c i) (proof : Audit c i a s e t)
    (rights : Every (Allowed l initial) e.localOps) (free : CallerFree c a s p) :
    t.mem.read p = s.mem.read p := by
  cases proof with
  | native path =>
    exact handshake_keep path rights p free
  | probe _ _ _ entry path _ _ =>
    exact (_root_.X86_64.discv5_challenge_find.equal.memorySafety _ s t _ entry path).2.1 p free
  | decode _ _ _ _ _ _ _ safe => exact safe.preserved p free
  | equal _ _ entry path _ =>
    have mem := (_root_.X86_64.discv5_equal.equal.abi _ s t _ entry path).2.2.2.1
    rw [mem]
  | node _ _ _ entry path _ _ =>
    exact (_root_.X86_64.discv5_node_find.equal.memorySafety _ s t _ entry path).2 p free
  | verify x _ _ _ _ _ _ _ _ start path _ _ =>
    exact VerifyLoan.keep free start path
  | sender _ _ _ path | recipient _ _ _ path =>
    exact (_root_.X86_64.discv5_copy.equal.memorySafety _ s t _ path.entry path.run).2 p free
  | derive _ _ _ _ _ path =>
    obtain ⟨x,entry,_,run⟩ := path.model
    obtain ⟨_,_,other,frame⟩ := x.serial
    have same := (DeriveKeys.X86_64.Schedule.independent x.continuation
      run.1 other.1 run.2 other.2).2
    subst s
    rw [same]
    exact frame p free
  | decrypt call _ _ entry path ret _ _ =>
    obtain ⟨_,_,run,result,_⟩ := MessageDecrypt.X86_64.native_serial entry
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.X86_64.returned_unique env.boundary.host.images path run ret
      (result.abi.pc.trans call.link)
    exact result.outside p free.1 free.2
  | put _ _ _ entry path _ =>
    have frame := (_root_.X86_64.discv5_session_put.equal.memorySafety _ _ _ _ s t _ entry path).1
    exact frame p free.1 free.2
  | add _ _ _ entry path _ =>
    exact (_root_.X86_64.discv5_node_add.equal.memorySafety _ s t _ _ entry path.1).2.2.1 p free
  | dispatch _ _ _ _ entry path _ _ _ =>
    exact HandleMessage.X86_64.outer_bytes entry path free.1 free.2

theorem DatagramCall.keep (h : DatagramCall c i es t)
    (away : ∀ a more x, Prefix c i (a :: more) x → CallerFree c a x p) :
    t.mem.read p = initial.mem.read p := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => z.mem.read p) ?_
  intro op more x event y here one rights
  exact caller_byte h.entry one rights (away op more x here)

end Discv5.OnHandshake.X86_64
