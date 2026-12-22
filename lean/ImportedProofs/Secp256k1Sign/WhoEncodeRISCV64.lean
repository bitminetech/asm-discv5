import ImportedProofs.Secp256k1Sign.WhoEncoded
import Equal.Discv5PacketEncodeRISCV64

noncomputable section

namespace Discv5.OnWhoareyou.RISCV64

open Discv5.Baseline
open Discv5.PacketEncode (packetScope)
open Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (PeerWrite)

set_option maxRecDepth 46000
set_option maxHeartbeats 3000000

theorem encode_pair (linked : LinkedImage) (p : Placement) (base : Address)
    (l : PacketEncode.Layout) (f : PacketEncode.Frame) (i k : PacketEncode.Input)
    (text : Address → Prop) (a b : Nat → Option (PeerWrite (translation p (packetScope l f text).protected
      (packetScope l f text).exclusive) p.ordinary))
    (m n : Nat) (s u : Machine) (left : Entry linked p base l f i text s)
    (right : Entry linked p base l f k text u) (pc : link s = link u)
    (flag : i.flag = k.flag) (size : i.message.size = k.message.size) :
    ∃ xs ys t v, Execution linked p base l f i text a m s xs t ∧
      Execution linked p base l f k text b n u ys v ∧
      Restored s t ∧ Restored u v ∧ Outcome p l f i text s t ∧ Outcome p l f k text u v ∧
      t.regs.get? .x10 = v.regs.get? .x10 ∧
      xs.observe (checkTrace linked p base l s i) = ys.observe (checkTrace linked p base l u k) := by
  have eq := RISCV64.discv5_packet_encode.equal
  obtain ⟨xs,t,run⟩ := (eq.termination linked p base l f i text a m s left).1
  obtain ⟨ys,v,other⟩ := (eq.termination linked p base l f k text b n u right).1
  have trace := eq.publicTrace.2.2 linked p base l f i k text a b m n s u left right
    pc flag size xs ys t v run other
  have reg := eq.disclosure linked p base l f i k text a b m n s u left right
    pc flag size xs ys t v run other
  exact ⟨xs,ys,t,v,run,other,eq.abi linked p base l f i text a m s left xs t run,
    eq.abi linked p base l f k text b n u right ys v other,
    eq.reference linked p base l f i text a m s left xs t run,
    eq.reference linked p base l f k text b n u right ys v other,reg.1,trace⟩

end Discv5.OnWhoareyou.RISCV64
