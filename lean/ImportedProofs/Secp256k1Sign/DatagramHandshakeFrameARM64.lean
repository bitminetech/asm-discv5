import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Secp256k1Sign.DatagramCallerReplayARM64

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.OnDatagram.ARM64 (handshake_keep)
open Bucket.ARM64 (Access)
open Crypto.ARM64.Imported (read8_of_cell)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : State} {i : Input} {c : Driver l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {p : Address}

def copyFree (s : State) (p : Address) :=
  ¬Copy.ARM64.Within (Copy.ARM64.destination s) (Copy.ARM64.size s) p

def CallerFree (c : Driver l code d b initial) (a : Part Access) (s : State) (p : Address) : Prop :=
  match a with
  | .native _ => ¬localByte l initial p
  | .child .probe => ¬ChallengeFind.ARM64.WriteRegion s p
  | .child .decode => ¬(deployment l initial.pc c.record).scope.exclusive p
  | .child .equal => True
  | .child .node => ¬(NodeFind.ARM64.stack s).Contains p
  | .child .verify => ¬(IDVerify.ARM64.callScope c.signature s).exclusive p
  | .child .sender | .child .recipient => copyFree s p
  | .child .derive => ¬(DeriveKeys.ARM64.scope c.derive s).exclusive p
  | .child .openMessage => ¬(MessageDecrypt.ARM64.parentScope
      (childPC initial.pc (targetChild .openMessage)) c.decryptCopy c.gcm s 1304 1304).exclusive p
  | .child .put => ¬Zero.ARM64.Within (s.sp-96) 96 p ∧
      ¬(Region.mk (s.sp-96-96) 96).Contains p ∧
      ¬Zero.ARM64.Within (SessionPut.ExpectedARM64.selectedAddress s) 112 p
  | .child .add => ¬(NodeAdd.ARM64.stack s).Contains p ∧
      ¬(NodeAdd.ARM64.tableLoan s).Contains p ∧ ¬(NodeAdd.ARM64.refreshLoan s).Contains p
  | .child .dispatch => code p ∧ ¬(Bucket.ARM64.stack s).Contains p

private theorem children : NodeAdd.ARM64.CheckedChildren :=
  ⟨_root_.ARM64.discv5_enr_endpoint.equal, _root_.ARM64.discv5_equal.equal,
    _root_.ARM64.discv5_node_find.equal, _root_.ARM64.discv5_ip_fits.equal,
    _root_.ARM64.discv5_bucket.equal, _root_.ARM64.discv5_node_count.equal,
    _root_.ARM64.discv5_zero.equal, _root_.ARM64.discv5_copy.equal⟩

theorem caller_byte (env : Entry c i) (visit : Visited c i s) (proof : Audit c i a s e t)
    (rights : Every (Allowed l initial) e.localOps) (free : CallerFree c a s p) :
    t.mem.read8 p = s.mem.read8 p := by
  cases proof with
  | native path =>
    have loaded := env.boundary.host.platform.image s visit
    exact read8_of_cell p (handshake_keep path rights loaded env.grants.apart
      (fun _ _ => rfl) p free)
  | probe _ _ _ entry path _ _ =>
    exact read8_of_cell p ((_root_.ARM64.discv5_challenge_find.equal.memorySafety
      s t _ entry path).2.1 p free)
  | decode x _ _ _ _ start path _ =>
    subst s
    exact read8_of_cell p ((OnAddNode.ARM64.retained path.1).2.2 p free)
  | equal _ _ entry path _ =>
    have keep := (_root_.ARM64.discv5_equal.equal.abi s t _ entry path).2.1
    have eq : t.mem = s.mem := congrArg (a₁ := Model.ByteEqual.ARM64.ambient t)
      (a₂ := Model.ByteEqual.ARM64.ambient s) State.mem keep.ambientEq
    rw [eq]
  | node _ _ _ entry path _ _ =>
    exact read8_of_cell p ((_root_.ARM64.discv5_node_find.equal.memorySafety
      s t _ entry path).2.1 p free)
  | verify x _ _ _ _ _ _ _ _ start path _ _ =>
    subst s
    exact read8_of_cell p ((OnAddNode.ARM64.retained path.1).2.2 p free)
  | sender _ _ _ path | recipient _ _ _ path =>
    exact read8_of_cell p ((_root_.ARM64.discv5_copy.equal.memorySafety
      s t _ path.entry path.run).2.1 p free)
  | derive _ _ _ _ _ path => exact read8_of_cell p (path.native.frame p free)
  | decrypt _ _ _ _ path _ _ safe =>
    apply read8_of_cell
    apply ENRDecode.ARM64.cryptoUnwritten path p
    exact fun op hit wrote => free ((safe op hit).2.1 p wrote)
  | put _ _ _ entry path _ =>
    have frame := (_root_.ARM64.discv5_session_put.equal.memorySafety _ _ s t _ entry path).1
    exact read8_of_cell p (frame.2 p free.1 free.2.1 free.2.2)
  | add _ _ _ entry path _ =>
    have native := (NodeAdd.ARM64.completed_native_retires entry children path).native
    have frame := (_root_.ARM64.discv5_node_add.equal.effects.2 s t _ entry native path.2.1).1
    exact read8_of_cell p (frame p free.1 free.2.1 free.2.2)
  | dispatch _ _ _ _ entry path _ _ _ =>
    exact HandleMessage.ARM64.outer_bytes entry path free.1 free.2

theorem DatagramCall.keep (h : DatagramCall c i es t)
    (away : ∀ a more x, Prefix c i (a :: more) x → CallerFree c a x p) :
    t.mem.read8 p = initial.mem.read8 p := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => z.mem.read8 p) ?_
  intro op more x event y here one rights
  exact caller_byte h.entry ⟨_,here⟩ one rights (away op more x here)

end Discv5.OnHandshake.ARM64
