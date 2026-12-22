import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Discv5OnMessagePacket.RISCV64Ledger

namespace Discv5.OnMessagePacket.RISCV64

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

def CallerFree (c : Driver p linked l code d b initial) (i : Input)
    (a : Part Access) (s : Machine) (q : Address) : Prop :=
  match a with
  | .native ops => ¬NativeBytes p initial ops (p.physical q)
  | .session => ¬SessionFind.RISCV64.OwnedPhysical p s (p.physical q)
  | .decrypt _ => ¬c.openRAM (p.physical q)
  | .dispatch _ => code q ∧ ¬(Bucket.RISCV64.stack s).Contains q
  | .scan _ => ¬ChallengeFind.RISCV64.OwnedPhysical p s (p.physical q)
  | .create _ => ¬c.mintLayout.owned (p.physical q)
  | .send .. => ¬SendWhoareyou.RISCV64.writablePhysical c.sender.layout (c.sendCPU s)
      i.capacity (p.physical q)

theorem caller_byte (proof : Audit c i a s e t) (free : CallerFree c i a s q) :
    (ramView p t).read8 q = (ramView p s).read8 q := by
  cases proof with
  | dispatch entry path _ _ _ =>
    exact HandleMessage.RISCV64.outer_bytes entry path free.1 free.2
  | native _ frame => exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (frame.ram.outside _ free)
  | session entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_session_find.equal.memorySafety p s t _ _ entry path).2 _ free
  | decrypt _ _ entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    obtain ⟨_,_,_,run,_,_,ram,_⟩ := MessageDecrypt.RISCV64.execute_wrapper entry (fun _ => none) 0
    rw [(path.unique entry.caller run).1]
    exact ram.outside _ free
  | scan entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_challenge_find.equal.memorySafety p s t _ _ entry path).2 _ free
  | create entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_challenge_new.equal.memorySafety.2 _ _ _ _ _ _ _ _ _ _ entry path).outside _ free
  | send entry path _ _ =>
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact (_root_.RISCV64.discv5_send_whoareyou.equal.memorySafety.2 _ _ _ _ _ _ _ entry path).outside _ free

end Discv5.OnMessagePacket.RISCV64
