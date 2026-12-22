import ImportedProofs.Discv5NodesRecord.DecoderLayout
import Proofs.Discv5NodesRecordARM64Prelude
import Requirements.Discv5ENRDecodeARM64

namespace Discv5.NodesRecord.ARM64

open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode.ARM64 (load64)
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (DecoderLayout ViewPlan CallerLayout EntryBuffers EncodedAt)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

structure Binding where
  target : ENRDecode.ARM64.Image.Callee → Address
  sha : Address
  keccak : Address
  calls : Hash.ARM64.CallWords

def deployment (l : Layout) (s : State) (images : Binding) : DecoderLayout :=
  ⟨childPC s.pc .decode,images.target,images.sha,images.keccak,images.calls,
    extent l.record,extent l.decoder,extent l.output,extent l.childStack⟩

theorem visible_read (plan : ViewPlan) (m : Memory) (a : Address)
    (visible : plan.visible a) : (plan.project m).canRead a 1 = true := by
  have grant := (plan.read m a).mpr (.inl visible)
  have ready := (plan.ready m a).mpr visible
  simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,grant,ready,Bool.not_false,Bool.and_true]

theorem exclusive_write (plan : ViewPlan) (m : Memory) (a : Address)
    (owned : plan.scope.exclusive a) (data : ¬plan.fetch a) : (plan.project m).canWrite a 1 = true := by
  have grant := (plan.write m a).mpr owned
  have off : ((plan.project m).perm a).x = false := by
    by_contra bad
    exact data (((plan.execute m a).mp (by simpa using bad)).2)
  simp only [Memory.canWrite,Memory.allPerm,grant,off,Bool.not_false,Bool.and_true]

variable {l : Layout} {desc : Descriptor l} {s u : State} {images : Binding}

theorem decoder_buffers (site : DecodeSite desc s u) (v : l.Valid) (target : l.target = .arm64)
    (small : desc.wire.size ≤ 300)
    (code : let d := deployment l s images
      (ENRDecode.ARM64.Image.program d.base d.target).CodeLoaded (d.view u).mem)
    (data : let d := deployment l s images
      ∀ a, l.childStack.Contains a ∨ l.output.Contains a → ¬d.instruction a)
    (separate : let d := deployment l s images
      ∀ i < (ENRDecode.ARM64.Image.program d.base d.target).code.length,
        ¬l.stack.Contains (d.base + BitVec.ofNat 64 i) ∧ ¬l.workspace.Contains (d.base + BitVec.ofNat 64 i)) :
    let d := deployment l s images
    EntryBuffers d.base d.target d.encoded d.scratch d.out d.stack 24 desc.wire (d.view u) := by
  intro d
  have regions := decoder_regions v
  have width : d.stack.bytes = 1968 := by
    change l.target.decoderBytes = _
    rw [target]; rfl
  have layout : CallerLayout d.encoded d.scratch d.out d.stack :=
    ⟨regions.scratch,regions.stack,width,regions.recordScratch,regions.recordOutput,regions.recordStack,
      regions.scratchOutput,regions.scratchStack,regions.outputStack⟩
  have visible (a : Address) (inRecord : l.record.Contains a) : d.plan.visible a :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr inRecord))))))
  have raw : RecordAt (recordView l (d.view u).mem.read8) desc.wire :=
    record_preserved site.bytes v small (fun a hit => d.plan.byte u.mem a (visible a hit))
  obtain ⟨⟨sized,lower,_,_,offset,count⟩,payload⟩ := byte_list (desc := desc) v small raw
  have input : EncodedAt (d.view u).mem d.encoded 24 desc.wire :=
    ⟨sized,lower,by change 24+desc.wire.size ≤ 328; omega,offset,count,payload⟩
  have first (i : Nat) (hi : i < 8) : d.plan.visible (l.decoder.base + BitVec.ofNat 64 i) := by
    refine .inr ⟨Layout.decoder_header v hi,?_⟩
    change (l.decoder.base + BitVec.ofNat 64 i).toNat < l.decoder.base.toNat + 8
    rw [window_base (Layout.decoder_inside v).1 (by change i < 10240; omega)]
    omega
  have cap : Rlp.Layout.WordAt (d.view u).mem.read8 d.scratch.base 0 d.scratch.bytes := by
    have word := load64 u.mem l.decoder.base 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,site.capacity] at word
    obtain ⟨bound,octets⟩ := word_at (m := u.mem.read8) (a := l.decoder.base) (start := 0)
      (n := 10240) word.symm (by decide)
    refine ⟨bound,?_⟩
    intro i
    exact (d.plan.byte u.mem _ (first (0 + i.val) (by omega))).trans (octets i)
  have align := Layout.child_alignment v
  rw [target] at align
  refine ⟨layout,input,⟨regions.scratch,(Layout.aligned v).2.2.2.2.1,by change 8 ≤ 10240; decide,cap⟩,
    ⟨regions.output,rfl,(Layout.aligned v).1⟩,site.input,site.scratch,site.output,?_,?_,?_,?_,?_,?_,?_,
    code,site.live,site.pc,?_,?_⟩
  · change u.sp = l.childStack.base + _
    rw [site.sp,Layout.childStack,target]
    exact (BitVec.sub_add_cancel _ _).symm
  · change u.sp.toNat % 16 = 0
    rw [site.sp]; exact align
  · intro a stack
    exact (d.plan.read u.mem a).mpr (.inr (.inl stack))
  · intro a stack
    exact exclusive_write d.plan u.mem a (.inl stack) (data a (.inl stack))
  · intro a hit
    exact visible_read d.plan u.mem a (visible a hit)
  · have grant : ∀ a, (Crypto.Baseline.Region.mk l.decoder.base 8).Contains a →
        (d.plan.project u.mem).canRead a 1 = true := by
      intro a hit
      apply visible_read
      refine .inr ⟨?_,hit.2⟩
      change l.decoder.base.toNat ≤ a.toNat ∧ a.toNat < l.decoder.base.toNat + 10240
      change l.decoder.base.toNat ≤ a.toNat ∧ a.toNat < l.decoder.base.toNat + 8 at hit
      omega
    have valid : (Crypto.Baseline.Region.mk l.decoder.base 8).Valid := by
      have fit : l.decoder.base.toNat + 10240 ≤ 2^64 := regions.scratch
      change l.decoder.base.toNat + 8 ≤ 2^64
      omega
    have read := Crypto.ARM64.Imported.caller_region_read _ _ valid grant 0 8 (by change 0+8 ≤ 8; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at read
    exact read
  · intro enough a hit
    exact exclusive_write d.plan u.mem a (.inr ⟨enough,.inr hit⟩) (data a (.inr hit))
  · intro i hi hit
    exact (separate i hi).1 ((Layout.stack_partition v).2.2.1.2 _ hit)
  · intro i hi hit
    exact (separate i hi).2 ((Layout.output_inside v).2 _ hit)

end Discv5.NodesRecord.ARM64
