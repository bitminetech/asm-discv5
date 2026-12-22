import ImportedProofs.Secp256k1Sign.WhoEncoded
import Equal.Discv5PacketEncodeARM64

namespace Discv5.OnWhoareyou.ARM64

open Discv5.Baseline
open Discv5.PacketEncode (packetScope)
open Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 46000
set_option maxHeartbeats 3000000

theorem encode_pair (p : Children) (calls : CallWords)
    (l : PacketEncode.Layout) (f : PacketEncode.Frame) (i k : PacketEncode.Input)
    (text : Address → Prop) (a b : Peer (packetScope l f text))
    (m n : Nat) (s u : State) (left : Entry p calls l f i text s)
    (right : Entry p calls l f k text u) (pc : s.pc = u.pc)
    (flag : i.flag = k.flag) (size : i.message.size = k.message.size) :
    ∃ xs ys t v, Execution p calls l f i text a m s xs t ∧
      Execution p calls l f k text b n u ys v ∧
      Restored s t ∧ Restored u v ∧ Outcome l f i text s t ∧ Outcome l f k text u v ∧
      t.readReg64 .x0 = v.readReg64 .x0 ∧
      xs.observe (checkTrace p l s i) = ys.observe (checkTrace p l u k) := by
  have eq := ARM64.discv5_packet_encode.equal
  obtain ⟨xs,t,run⟩ := (eq.termination p calls l f i text a m s left).1
  obtain ⟨ys,v,other⟩ := (eq.termination p calls l f k text b n u right).1
  have trace := eq.publicTrace.2.2 p calls l f i k text a b m n s u left right
    pc flag size xs ys t v run other
  have reg := eq.disclosure p calls l f i k text a b m n s u left right
    pc flag size xs ys t v run other
  exact ⟨xs,ys,t,v,run,other,eq.abi p calls l f i text a m s left xs t run,
    eq.abi p calls l f k text b n u right ys v other,
    eq.reference p calls l f i text a m s left xs t run,
    eq.reference p calls l f k text b n u right ys v other,reg.1,trace⟩

end Discv5.OnWhoareyou.ARM64
