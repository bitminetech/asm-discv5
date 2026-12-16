import ImportedProofs.Discv5SendMessage.RISCV64Ready

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

theorem encode_call {linked} {base stop : Address}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m (ramView p s))
    (args : Routed s l i)
    (grant : HeaderAccess p base stop l.output.base s)
    (span : ∀ j < 3, Mapping p (scope l code).protected (l.output.base+BitVec.ofNat 64 (8*j)))
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (head : s.regs.get? .x20 = some l.header.base) (dst : s.regs.get? .x9 = some l.target.base)
    (sp : s.regs.get? .x2 = some l.childSP)
    (region : let h := outputHeader p base l.scratch.base s
      ∀ t, Kept h t → t.mem = h.mem → Ready p t base stop)
    (aligned : Sail.BitVec.access (childPC base .encode) 0 = 0#1)
    (a : l.isa = .riscv64)
    (access : ReadAccess p (encodeStart p base l i s) l)
    (host : EncoderPlatform linked p (childPC base .encode) (encodeStart p base l i s) (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code))
    (peer : Nat → Option (Reseed.RISCV64.PeerWrite (PacketEncode.RISCV64.translation p
      (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)).protected
      (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)).exclusive) p.ordinary)) (tick : Nat) :
    let child := encodeStart p base l i s
    BodyReplay base stop s
      (outputHeaderTrace base l.scratch.base ++ encodeTrace base) child ∧
      child.regs.get? .PC = some (childPC base .encode) ∧ link child = sitePC base 93 ∧ stackPointer child = l.childSP ∧
      AtEncoder l i r (ramView p child) ∧
    PacketEncode.RISCV64.Entry linked p (childPC base .encode) (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) child ∧
    ∃ tr t status,
      PacketEncode.RISCV64.Execution linked p (childPC base .encode) (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick child tr t ∧
      PacketEncode.RISCV64.Restored child t ∧ t.regs.get? .x10 = some status ∧
      EncoderResult l i 0 (encoderLoan l code) (ramView p child) (ramView p t) status ∧
      Dispatch l i (ramView p child) (ramView p t) status ∧
      Preserved l code (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 93) ∧ stackPointer t = l.childSP := by
  obtain ⟨path,target,ret,ptr,abi,atCall,kept⟩ :=
    prepare_encode v sep input prep route args grant span pc work head dst sp region aligned
  have validEntry := encoder_entry v sep.text a ptr access abi atCall.header atCall.body host
  obtain ⟨tr,t,status,exec,restored,reg,result,dispatch⟩ :=
    invoke_encoder v atCall.queue atCall.body validEntry peer tick
  refine ⟨path,target,ret,ptr,atCall,validEntry,tr,t,status,exec,restored,reg,result,dispatch,
    kept.trans (encoder_preserves v result),?_,?_⟩
  · exact restored.1.trans (congrArg some ret)
  · unfold stackPointer
    rw [restored.2.1]
    exact ptr

end Discv5.SendMessage.RISCV64
