import ImportedProofs.Discv5SendMessage.ARM64Guard
import ImportedProofs.Discv5SendMessage.Dispatch
import Equal.Discv5PacketEncodeARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {s : State}


structure EncoderPlatform (p : PacketEncode.ARM64.Children) (calls : PacketEncode.ARM64.CallWords)
    (s : State) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  entry : PacketEncode.ARM64.SaveEntry p calls s
  host : (e.statusChoice input).status = 0 → PacketEncode.ARM64.HeaderHost s.pc p e f text
    (PacketEncode.ARM64.checkedState e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.ARM64.CipherHost p e f text
    (PacketEncode.ARM64.checkedState e s input)
  read : ∀ k < 12, s.mem.canRead (Bucket.ARM64.slot (PacketEncode.ARM64.privateSP s) k) 8 = true

theorem encoder_entry {p calls} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (text : Layout.TextSeparate l code)
    (arch : l.isa = .arm64) (ptr : s.sp = l.childSP)
    (access : ReadAccess s l)
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (hdr : ReadyHeader s.mem l i) (body : ReadyBody s.mem l i)
    (host : EncoderPlatform p calls s (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    PacketEncode.ARM64.Entry p calls (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s := by
  have data := encoder_arguments hdr body count
  have guard := encoder_guard v arch ptr access abi data
  exact ⟨loan_workspace v text count,arch,ptr.symm,host.entry,guard,abi,data,
    host.host,host.cipher,host.read⟩

theorem invoke_encoder {p calls} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (queue : Queue s.mem l i) (body : ReadyBody s.mem l i)
    (entry : PacketEncode.ARM64.Entry p calls (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s)
    (peer : PacketEncode.ARM64.Peer (PacketEncode.packetScope (l.encoder (selected i) count) l.frame (encoderLoan l code))) (tick : Nat) :
    ∃ tr t status,
      PacketEncode.ARM64.Execution p calls (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick s tr t ∧
      PacketEncode.ARM64.Restored s t ∧ t.readReg64 .x0 = status ∧
      EncoderResult l i count (encoderLoan l code) s.mem t.mem status ∧
      Dispatch l i s.mem t.mem status := by
  have finishes := ARM64.discv5_packet_encode.equal.termination p calls _ _ _ _ peer tick s entry
  obtain ⟨tr,t,run⟩ := finishes.1
  have result := ARM64.discv5_packet_encode.equal.reference p calls _ _ _ _ peer tick s entry tr t run
  have abi := ARM64.discv5_packet_encode.equal.abi p calls _ _ _ _ peer tick s entry tr t run
  obtain ⟨status,reg,ok⟩ := result
  exact ⟨tr,t,status,run,abi,reg,ok,after_encoder v queue body ok⟩

end Discv5.SendMessage.ARM64
