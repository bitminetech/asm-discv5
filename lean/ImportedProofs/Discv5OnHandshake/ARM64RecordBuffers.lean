import ImportedProofs.Discv5OnHandshake.RecordBytes
import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5OnAddNode.ARM64Invocation
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (DecoderLayout ViewPlan CallerLayout EntryBuffers EncodedAt)
open Discv5.Bucket.ARM64 (offset_in)

open SendMessage (Layout Within)
open OnMessagePacket (childArea callSP)
open PacketEncode.ARM64 (fixedRegs)
open OnAddNode.ARM64 (Binding visible_read exclusive_write load64)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : State} {images : Binding}

theorem record_args (site : AtChild base l q .decode u) (work : q.work = l.scratch.base) :
    u.readReg64 (.gpr 0) = (embedded l).base ∧
    u.readReg64 (.gpr 1) = (arena l).base ∧
    u.readReg64 (.gpr 2) = (publication l).base := by
  have a := site.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact a

def deployment (l : Layout) (base : Word) (images : Binding) : DecoderLayout :=
  ⟨childPC base (targetChild .decode),images.target,images.sha,images.keccak,images.calls,
    embedded l,arena l,publication l,childArea (callSP l) 1968⟩

theorem decoder_buffers (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i u.mem)
    (header : u.mem.read64 (arena l).base = 10240)
    (code : let d := deployment l base images
      (ENRDecode.ARM64.Image.program d.base d.target).CodeLoaded (d.view u).mem)
    (data : let d := deployment l base images
      ∀ a, (childArea (callSP l) 1968).Contains a ∨ (publication l).Contains a → ¬d.instruction a)
    (separate : let d := deployment l base images
      ∀ i < (ENRDecode.ARM64.Image.program d.base d.target).code.length,
        ¬l.stack.Contains (d.base + BitVec.ofNat 64 i) ∧ ¬l.scratch.Contains (d.base + BitVec.ofNat 64 i)) :
    let d := deployment l base images
    EntryBuffers d.base d.target d.encoded d.scratch d.out d.stack 24 i.record (d.view u) := by
  intro d
  obtain ⟨arg1,arg2,arg3⟩ := record_args site work
  have regions := record_areas v 1968 (by decide)
  have small := dec.record_size.2
  have width : d.stack.bytes = 1968 := rfl
  have layout : CallerLayout d.encoded d.scratch d.out d.stack :=
    ⟨regions.scratch.1,regions.stack.1,width,regions.recordScratch,regions.recordOutput,regions.recordStack,
      regions.scratchOutput,regions.scratchStack,regions.outputStack⟩
  have visible (a : Address) (inRecord : (embedded l).Contains a) : d.plan.visible a :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr inRecord))))))
  have raw : EmbeddedAt l i (d.view u).mem :=
    rawAt.preserve v dec (fun a hit => d.plan.byte u.mem a (visible a hit))
  obtain ⟨⟨sized,lower,_,_,offset,count⟩,payload⟩ := raw.byteList v dec
  have input : EncodedAt (d.view u).mem d.encoded 24 i.record :=
    ⟨sized,lower,by change 24 + i.record.size ≤ 324; omega,offset,count,payload⟩
  have first (i : Nat) (hi : i < 8) : d.plan.visible ((arena l).base + BitVec.ofNat 64 i) := by
    refine .inr ⟨arena_head v hi,?_⟩
    change ((arena l).base + BitVec.ofNat 64 i).toNat < (arena l).base.toNat + 8
    have fit : (arena l).base.toNat + 10240 ≤ 2^64 := regions.scratch.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    omega
  have cap : Rlp.Layout.WordAt (d.view u).mem.read8 d.scratch.base 0 d.scratch.bytes := by
    have word := load64 u.mem (arena l).base 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,header] at word
    obtain ⟨bound,octets⟩ := OnAddNode.word_at (m := u.mem.read8) (a := (arena l).base) (start := 0)
      (n := 10240) word.symm (by decide)
    refine ⟨bound,?_⟩
    intro i
    exact (d.plan.byte u.mem _ (first (0 + i.val) (by omega))).trans (octets i)
  have align := site.aligned
  refine ⟨layout,input,⟨regions.scratch.1,regions.align.2.1,by change 8 ≤ 10240; decide,cap⟩,
    ⟨regions.output.1,rfl,regions.align.2.2⟩,arg1,arg2,arg3,?_,?_,?_,?_,?_,?_,?_,
    code,site.live,site.pc,?_,?_⟩
  · change u.sp = (childArea (callSP l) 1968).base + _
    rw [site.sp,OnMessagePacket.childArea]
    exact (BitVec.sub_add_cancel _ _).symm
  · change u.sp.toNat % 16 = 0
    rw [site.sp]; exact align
  · intro a stack
    exact (d.plan.read u.mem a).mpr (.inr (.inl stack))
  · intro a stack
    exact exclusive_write d.plan u.mem a (.inl stack) (data a (.inl stack))
  · intro a hit
    exact visible_read d.plan u.mem a (visible a hit)
  · have grant : ∀ a, (Crypto.Baseline.Region.mk (arena l).base 8).Contains a →
        (d.plan.project u.mem).canRead a 1 = true := by
      intro a hit
      apply visible_read
      refine .inr ⟨?_,hit.2⟩
      change (arena l).base.toNat ≤ a.toNat ∧ a.toNat < (arena l).base.toNat + 10240
      change (arena l).base.toNat ≤ a.toNat ∧ a.toNat < (arena l).base.toNat + 8 at hit
      omega
    have valid : (Crypto.Baseline.Region.mk (arena l).base 8).Valid := by
      have fit : (arena l).base.toNat + 10240 ≤ 2^64 := regions.scratch.1
      change (arena l).base.toNat + 8 ≤ 2^64
      omega
    have read := Crypto.ARM64.Imported.caller_region_read _ _ valid grant 0 8 (by change 0+8 ≤ 8; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at read
    exact read
  · intro enough a hit
    exact exclusive_write d.plan u.mem a (.inr ⟨enough,.inr hit⟩) (data a (.inr hit))
  · intro i hi hit
    exact (separate i hi).1 (regions.stack.2 _ hit)
  · intro i hi hit
    exact (separate i hi).2 (regions.output.2 _ hit)

end Discv5.OnHandshake.ARM64
