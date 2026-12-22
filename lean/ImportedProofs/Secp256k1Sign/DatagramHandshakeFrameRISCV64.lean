import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenUnique
import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Secp256k1Sign.DatagramKeyFrameRISCV64

namespace Discv5.OnHandshake.RISCV64

open Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement)
open Discv5.Hash.RISCV64 (LinkedImage)
open PacketEncode.RISCV64 (ramView)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : Machine} {i : Input}
  {p : Placement} {linked : LinkedImage} {c : Driver p linked l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {q : Address}

def CallerFree (c : Driver p linked l code d b initial)
    (a : Part Access) (s : Machine) (q : Address) : Prop :=
  match a with
  | .native ops => ¬OnMessagePacket.RISCV64.NativeBytes p initial ops (p.physical q)
  | .child .probe => ¬ChallengeFind.RISCV64.OwnedPhysical p s (p.physical q)
  | .child .decode => ¬decoderRAM l p (p.physical q)
  | .child .equal => True
  | .child .node => ¬NodeFind.RISCV64.OwnedPhysical p s (p.physical q)
  | .child .verify => ¬c.signatureRAM s (p.physical q)
  | .child .sender | .child .recipient =>
    ¬Copy.RISCV64.outputBacking (copyMap p) s (p.physical q).toNat
  | .child .derive => KeyFree c.derive s (p.physical q)
  | .child .openMessage => ¬c.openRAM (p.physical q)
  | .child .put => ¬SessionPut.RISCV64.OwnedPhysical p s (p.physical q)
  | .child .add => ¬NodeAdd.RISCV64.OwnsPhysical p s (p.physical q)
  | .child .dispatch => code q ∧ ¬(Bucket.RISCV64.stack s).Contains q

theorem caller_byte (proof : Audit c i a s e t) (free : CallerFree c a s q) :
    (ramView p t).read8 q = (ramView p s).read8 q := by
  cases proof with
  | dispatch _ _ _ _ entry path _ _ _ =>
    exact HandleMessage.RISCV64.outer_bytes entry path free.1 free.2
  | native _ frame =>
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (frame.ram.outside _ free)
  | probe _ _ _ entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_challenge_find.equal.memorySafety p s t _ _ entry path).2 _ free
  | decode x _ _ start _ _ ram _ _ done _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    have frame := done.live.frame
    rw [ram,start] at frame
    exact frame.outside _ free
  | equal _ _ entry path _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    have same := (_root_.RISCV64.discv5_equal.equal.abi _ _ _ _ entry path).2.memory
    rw [same]
  | node _ _ _ entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_node_find.equal.memorySafety p s t _ _ entry path).2 _ free
  | verify x _ _ _ _ _ _ _ _ start mapping path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    obtain ⟨_,_,grant⟩ := mapping
    obtain ⟨run,_⟩ := path.1
    have frame := run.ram
    rw [grant,start] at frame
    exact frame.outside _ free
  | sender _ _ _ path | recipient _ _ _ path =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ path.entry path.run).2.2.2.1 _ free
  | derive _ _ _ _ _ _ path =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    obtain ⟨x,start,_,run,_⟩ := path.model
    exact key_keep start run free
  | decrypt _ _ _ _ entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    obtain ⟨_,_,_,run,_,_,ram,_⟩ := MessageDecrypt.RISCV64.execute_wrapper entry (fun _ => none) 0
    rw [(path.unique entry.caller run).1]
    exact ram.outside _ free
  | put _ _ _ entry path _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_session_put.equal.memorySafety p s t _ _ entry path).2.1 _ free
  | add _ _ _ entry path _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_node_add.equal.memorySafety p s _ t _ _ entry path.1).2.2.1.2 _ free

end Discv5.OnHandshake.RISCV64
