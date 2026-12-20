import ImportedProofs.Secp256k1Sign.RecordEnvelope
import ImportedProofs.Secp256k1Sign.RecordWriteRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
open Discv5.StoreBE.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.RLPHeader.RISCV64

set_option maxRecDepth 28000
set_option maxHeartbeats 1800000

structure HeaderWindow (layout : TranslatedMemory) (p : Placement) (base state work : Address)
    (s : Machine) : Prop extends Space state work where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : (textRegion base).Valid
  loaded : CodeLoaded p base s
  mapping : ∀ q, p.physical q = layout.backing q
  exclusive : Exclusive layout work 2112
  ptr : s.regs.get? .x10 = some (pointer s)
  data : s.regs.get? .x11 = some (inputValue s)
  size : s.regs.get? .x12 = some (tag s)
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  executable : p.executable (link s)
  platform : LinuxBoundary p s (textRegion base) ⟨work,2112⟩

structure HeaderPosition (kind : Envelope) (work : Address) (x : Input) (s : Machine) : Prop where
  early : (payload x).length ≤ 233
  dest : pointer s = kind.dest work
  size : inputValue s = BitVec.ofNat 64 (kind.amount (payload x).length)
  listTag : tag s = 0xc0#64

variable {state work : Address} {x : Input} {kind : Envelope} {s t : Machine}
  {p : Placement} {base : Address} {layout : TranslatedMemory} {m : Arm64.Memory}

theorem HeaderPosition.extent (pos : HeaderPosition kind work x s) :
    output s = kind.span work (payload x).length := by
  rw [output,result,pos.dest,pos.size,pos.listTag]
  rfl

theorem HeaderPosition.entry (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow layout p base state work s) : Entry p s base := by
  obtain ⟨dest,room⟩ := kind.region loan.toSpace pos.early
  refine ⟨loan.pc,loan.aligned,loan.extent,?_,?_,loan.loaded,.inr pos.listTag,loan.ptr,loan.data,
    loan.size,loan.stack,loan.linkReg,loan.linkAligned,loan.linkOutside,loan.executable,?_⟩
  · rw [pos.extent]; exact dest.valid
  · rw [pos.extent]; exact room
  rw [pos.extent]
  let os := loan.platform
  exact ⟨os.user,os.profile,os.fetchRAM,fun u keep frame q hit =>
    os.storeRAM u keep frame q (dest.contained q hit),os.execGrant,
    fun q hit => os.writeGrant q (dest.contained q hit),os.codeOrdinary,
    fun q hit => os.outputOrdinary q (dest.contained q hit),
    fun a b hit inside => os.disjoint a b hit (dest.contained b inside),
    fun a b ha hb => os.distinct a b (dest.contained a ha) (dest.contained b hb)⟩

theorem HeaderPosition.run (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow layout p base state work s) (view : layout.Agrees s m)
    (prior : Buffer m work (payload x)) :
    ∃ t trace, EncodedHeader p base (BitVec.ofNat 64 (kind.amount (payload x).length)) s t trace ∧
      layout.Agrees t (m.writeBytes (kind.dest work) (kind.bytes (payload x).length)) ∧
      Envelope.Written kind state work x m (m.writeBytes (kind.dest work) (kind.bytes (payload x).length)) ∧
      t.regs.get? .x10 = some (kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length) := by
  obtain ⟨t,trace,done⟩ := encode_header (pos.entry loan) pos.size pos.listTag
  have exactWrite := kind.written loan.toSpace pos.early prior
  have exclusive : Exclusive layout (kind.dest work) (kind.bytes (payload x).length).length := by
    obtain ⟨_,_,_,fit⟩ := kind.bounds pos.early
    intro j hj q seen
    have rule := loan.exclusive (kind.offset+j) (by omega) q seen
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at rule
    exact rule
  refine ⟨t,trace,done,(done.project view loan.mapping pos.dest exclusive).1,exactWrite,?_⟩
  rw [done.cursor,pos.dest];rfl

end Discv5.RecordBuild.RISCV64
