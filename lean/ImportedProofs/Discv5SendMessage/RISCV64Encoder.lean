import ImportedProofs.Discv5SendMessage.RISCV64Guard
import ImportedProofs.Discv5SendMessage.Dispatch
import Equal.Discv5PacketEncodeRISCV64

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.Bucket.RISCV64 (stackPointer)

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

open Discv5.LogDistance.RISCV64 (link)

structure EncoderPlatform (linked : PacketEncode.RISCV64.LinkedImage) (p : Placement) (base : Address)
    (s : Machine) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  entry : PacketEncode.RISCV64.SaveEntry linked p s base (link s)
  region : ∀ t, PacketEncode.RISCV64.Frame p s t → PacketEncode.RISCV64.RouteReady linked p t base (link s)
  host : (e.statusChoice input).status = 0 → PacketEncode.RISCV64.BodyHost linked p base (link s) e f input text
    (PacketEncode.RISCV64.checkedState linked p base e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.RISCV64.CipherHost linked p base e f text
    (PacketEncode.RISCV64.checkedState linked p base e s input)
  restore : (e.statusChoice input).status = 0 → ∀ t,
    PacketEncode.RISCV64.CipherState p text (PacketEncode.RISCV64.checkedState linked p base e s input) t →
    ∀ u, PacketEncode.RISCV64.Routing t u → PacketEncode.RISCV64.RestorePlatform linked p s u base
  unique : PacketEncode.RISCV64.UniqueBacking p e f text
  rejection : ∀ u, PacketEncode.RISCV64.Routing (PacketEncode.RISCV64.initialArgs p base e s input) u →
    PacketEncode.RISCV64.RestorePlatform linked p s u base

theorem encoder_entry {linked base} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (text : Layout.TextSeparate l code)
    (arch : l.isa = .riscv64) (ptr : stackPointer s = l.childSP)
    (access : ReadAccess p s l)
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (hdr : ReadyHeader (ramView p s) l i) (body : ReadyBody (ramView p s) l i)
    (host : EncoderPlatform linked p base s (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    PacketEncode.RISCV64.Entry linked p base (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s := by
  have data := encoder_arguments hdr body count
  have guard := encoder_guard v arch ptr access abi data
  exact ⟨loan_workspace v text count,arch,ptr.symm,host.entry,host.region,guard,data,
    host.host,host.cipher,host.restore,host.unique,host.rejection⟩

theorem invoke_encoder {linked base} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (queue : Queue (ramView p s) l i) (body : ReadyBody (ramView p s) l i)
    (entry : PacketEncode.RISCV64.Entry linked p base (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s)
    (peer : Nat → Option (Reseed.RISCV64.PeerWrite (PacketEncode.RISCV64.translation p
      (PacketEncode.packetScope (l.encoder (selected i) count) l.frame (encoderLoan l code)).protected
      (PacketEncode.packetScope (l.encoder (selected i) count) l.frame (encoderLoan l code)).exclusive) p.ordinary)) (tick : Nat) :
    ∃ tr t status,
      PacketEncode.RISCV64.Execution linked p base (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick s tr t ∧
      PacketEncode.RISCV64.Restored s t ∧ t.regs.get? .x10 = some status ∧
      EncoderResult l i count (encoderLoan l code) (ramView p s) (ramView p t) status ∧
      Dispatch l i (ramView p s) (ramView p t) status := by
  have finishes := RISCV64.discv5_packet_encode.equal.termination linked p base _ _ _ _ peer tick s entry
  obtain ⟨tr,t,run⟩ := finishes.1
  have result := RISCV64.discv5_packet_encode.equal.reference linked p base _ _ _ _ peer tick s entry tr t run
  have abi := RISCV64.discv5_packet_encode.equal.abi linked p base _ _ _ _ peer tick s entry tr t run
  obtain ⟨status,reg,ok⟩ := result
  exact ⟨tr,t,status,run,abi,reg,ok,after_encoder v queue body ok⟩

end Discv5.SendMessage.RISCV64
