import ImportedProofs.Discv5PacketEncode.RISCV64Descriptors
import ImportedProofs.Discv5PacketEncode.SegmentBounds
import Proofs.Discv5PacketEncodeRISCV64Sealed

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

def SegmentArgs (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (kind : Segment) (t : Machine) : Prop :=
  t.regs.get? .x10 = some (kind.dst l f i a) ∧
  t.regs.get? .x11 = some (kind.src l f) ∧
  t.regs.get? .x12 = some (kind.count i a)

theorem work_areas (arch : f.isa = .riscv64) :
    f.plain.base = f.workingSP + 112#64 ∧
    f.masked.base = f.workingSP + 632#64 ∧
    f.ciphertext.base = f.workingSP + 1152#64 := by
  obtain ⟨first,second,third,_⟩ := f.list_addresses
  have bias : f.listBias = 112 := by rw [Frame.listBias,arch]; rfl
  rw [bias] at first second third
  exact ⟨first,second,third⟩

theorem plain_args (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 117))
    (arch : f.isa = .riscv64) (sp : s.regs.get? .x2 = some f.workingSP)
    (head : s.regs.get? .x9 = some l.head) (sizes : Buffers l i a)
    (length : s.regs.get? .x5 = some (BitVec.ofNat 64 (clear i a).size - 16#64)) :
    let t := toMaskArgs s base f.workingSP l.head (BitVec.ofNat 64 (clear i a).size - 16#64)
    BodyReplay linked base stop s (toMaskTrace linked s base f.workingSP l.head) t ∧
    t.regs.get? .PC = some (sitePC linked base 120) ∧
    SegmentArgs l f i a .plain t ∧ t.mem = s.mem := by
  obtain ⟨run,c,dst,src,len,keep,_⟩ := toMask_path region pc sp head length
  refine ⟨run,c,⟨?_,src,?_⟩,keep⟩
  · rw [dst,Segment.dst,(work_areas arch).1,BitVec.add_assoc]; rfl
  · rw [len,(Segment.counts sizes).1]

theorem masked_args (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 133))
    (arch : f.isa = .riscv64) (sp : s.regs.get? .x2 = some f.workingSP)
    (out : s.regs.get? .x10 = some (l.packet.base + 40#64)) (sizes : Buffers l i a)
    (header : s.regs.get? .x23 = some (BitVec.ofNat 64 (clear i a).size)) :
    let t := fromMaskArgs s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    BodyReplay linked base stop s (fromMaskTrace linked s base f.workingSP) t ∧
    t.regs.get? .PC = some (sitePC linked base 135) ∧
    SegmentArgs l f i a .masked t ∧ t.mem = s.mem := by
  obtain ⟨run,c,src,len,keep,_⟩ := fromMask_path region pc sp header
  refine ⟨run,c,⟨?_,?_,?_⟩,keep⟩
  · simp [fromMaskArgs,fromMask1,advanceData,read_put_other,out,Segment.dst]
  · rw [src,Segment.src,(work_areas arch).2.1,BitVec.add_assoc]; rfl
  · rw [len,(Segment.counts sizes).2.1]

theorem view_word (p : Placement) (s : Machine) (b : Address) :
    (ramView p s).read64 b = mappedBytes (view p s) b 8 := by
  apply read_word
  intro k hk
  exact (Discv5.IPLAN.RISCV64.mapped_octet (view p s) b k hk).symm

theorem sealed_args {dest sp : Address} (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 151))
    (dst : s.regs.get? .x25 = some dest) (ptr : s.regs.get? .x2 = some sp)
    (aReady : Ready linked p (tailSource1 s base dest) base stop)
    (bReady : Ready linked p (tailSource2 s base dest sp) base stop)
    (cReady : Ready linked p (tailSourceArgs s base dest sp) base stop)
    (grant : WordRead p (put (tailSourceArgs s base dest sp) .nextPC (fallPC linked base 154)) (sp+1168#64))
    (arch : f.isa = .riscv64) (work : sp = f.workingSP)
    (out : dest = Segment.sealedBody.dst l f i a)
    (input : EncodedByteList (ramView p s) f.ciphertext.base (cipherList i a)) :
    let t := sealedArgs s base dest sp (Segment.sealedBody.count i a)
    BodyReplay linked base stop s (sealedTrace linked s base dest sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 155) ∧
    SegmentArgs l f i a .sealedBody t ∧ t.mem = s.mem := by
  have read : mappedBytes (view p s) (sp+1168#64) 8 = Segment.sealedBody.count i a := by
    have word := input.count
    rw [(work_areas arch).2.2,BitVec.add_assoc,view_word] at word
    rw [work]
    exact word
  obtain ⟨run,c,d,src,len,keep⟩ := sealed_path start pc dst ptr aReady bReady cReady grant read
  refine ⟨run,c,⟨d.trans (congrArg some out),?_,len⟩,keep⟩
  rw [src,work,Segment.src,(work_areas arch).2.2,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.RISCV64
