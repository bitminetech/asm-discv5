import ImportedProofs.Discv5SendMessage.X86_64Guard
import ImportedProofs.Discv5SendMessage.Dispatch
import Equal.Discv5PacketEncodeX86_64

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline

set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {s : Cpu}


structure EncoderPlatform (p : PacketEncode.X86_64.Children) (calls : PacketEncode.X86_64.CallWords)
    (g : Copy.X86_64.Grants) (auth : Crypto.Baseline.Authority)
    (s : Cpu) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  entry : PacketEncode.X86_64.SaveEntry p calls s
  host : (e.statusChoice input).status = 0 → PacketEncode.X86_64.HeaderHost s.rip p g e f text
    (PacketEncode.X86_64.checkedState e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.X86_64.CipherHost p auth e f text
    (PacketEncode.X86_64.checkedState e s input)
  canon : canonical (NodeAdd.X86_64.continuation s) = true

theorem encoder_entry {p calls g auth} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (text : Layout.TextSeparate l code)
    (arch : l.isa = .x86_64) (ptr : s.regs.rsp = l.childSP)
    (access : ReadAccess s l)
    (abi : EncoderArgs s (l.encoder (selected i) count))
    (hdr : ReadyHeader (byteView s.mem) l i) (body : ReadyBody (byteView s.mem) l i)
    (host : EncoderPlatform p calls g auth s (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    PacketEncode.X86_64.Entry p calls g auth (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s := by
  have data := encoder_arguments hdr body count
  have guard := encoder_guard v arch ptr access abi data
  exact ⟨loan_workspace v text count,arch,ptr.symm,host.entry,guard,abi,data,
    host.host,host.cipher,host.canon⟩

theorem invoke_encoder {p calls g auth} {count : Word} {code : Address → Prop}
    (v : l.Valid i) (queue : Queue (byteView s.mem) l i) (body : ReadyBody (byteView s.mem) l i)
    (entry : PacketEncode.X86_64.Entry p calls g auth (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) s)
    (peer : PacketEncode.X86_64.Peer (PacketEncode.packetScope (l.encoder (selected i) count) l.frame (encoderLoan l code))) (tick : Nat) :
    ∃ tr t status,
      PacketEncode.X86_64.Execution p calls g auth (l.encoder (selected i) count) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick s tr t ∧
      PacketEncode.X86_64.Restored s t ∧ t.regs.rax = status ∧
      EncoderResult l i count (encoderLoan l code) (byteView s.mem) (byteView t.mem) status ∧
      Dispatch l i (byteView s.mem) (byteView t.mem) status := by
  have finishes := X86_64.discv5_packet_encode.equal.termination p calls g auth _ _ _ _ peer tick s entry
  obtain ⟨tr,t,run⟩ := finishes.1
  have result := X86_64.discv5_packet_encode.equal.reference p calls g auth _ _ _ _ peer tick s entry tr t run
  have abi := X86_64.discv5_packet_encode.equal.abi p calls g auth _ _ _ _ peer tick s entry tr t run
  obtain ⟨status,reg,ok⟩ := result
  exact ⟨tr,t,status,run,abi,reg,ok,after_encoder v queue body ok⟩

end Discv5.SendMessage.X86_64
