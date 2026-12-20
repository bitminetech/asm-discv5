import ImportedProofs.Secp256k1Sign.RecordSpace
import ImportedProofs.Secp256k1Sign.RecordWriteRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.RLPBytes.RISCV64

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure FieldWindow (layout : TranslatedMemory) (p : Placement) (base state work : Address)
    (s : Machine) : Prop extends Space state work where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : (textRegion base).Valid
  loaded : CodeLoaded p base s
  mapping : ∀ q, p.physical q = layout.backing q
  observed : ∀ q, (⟨state,2096⟩ : Region).Contains q → layout.observed q
  exclusive : Exclusive layout work 2112
  ptr : s.regs.get? .x10 = some (pointer s)
  data : s.regs.get? .x11 = some (source s)
  size : s.regs.get? .x12 = some (inputValue s)
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  executable : p.executable (link s)
  platform : LinuxBoundary p s (textRegion base) (input s) (output p s)

structure FieldPosition (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) (part : Part) (s : Machine) (m : Arm64.Memory) : Prop where
  table : StateInput m state x sk
  iteration : Iteration x i e
  ptr : source s = part.dataAddress (location state i)
  size : (inputValue s).toNat = (m.read8 (part.sizeAddress (location state i))).toNat
  cursor : pointer s = work + BitVec.ofNat 64 (part.prefix x i e).length
  prior : Buffer m work (part.prefix x i e)

variable {state work base : Address} {x : Input} {sk : Vector UInt8 32}
    {i : Nat} {e : EntrySet.Entry} {part : Part} {s t : Machine} {p : Placement}
    {m : Arm64.Memory} {layout : TranslatedMemory}

theorem FieldPosition.bytes (pos : FieldPosition state work x sk i e part s m)
    (loan : FieldWindow layout p base state work s) (ram : layout.Agrees s m) :
    dataBytes p s = (part.contents e).map UInt8.toBitVec := by
  apply part_bytes part pos.table pos.iteration pos.ptr pos.size
  intro j fit
  let addr := part.dataAddress (location state i) + BitVec.ofNat 64 j
  have src := (loan.toSpace.field_regions pos.iteration part).1
  have inside := loan.observed addr (src.contained _ (offset_in src.valid fit))
  change (s.mem[(p.physical addr).toNat]?).getD 0 = _
  rw [loan.mapping]
  exact ram _ inside

theorem FieldPosition.entry (pos : FieldPosition state work x sk i e part s m)
    (loan : FieldWindow layout p base state work s) (ram : layout.Agrees s m) :
    Entry p s base := by
  obtain ⟨read,write,endOK,_⟩ := loan.toSpace.field_regions pos.iteration part
  have size := pos.size.trans (pos.table.part pos.iteration part).1
  have data := pos.bytes loan ram
  refine ⟨loan.pc,loan.aligned,loan.extent,?_,?_,?_,loan.loaded,loan.ptr,loan.data,loan.size,
    loan.stack,loan.linkReg,loan.linkAligned,loan.linkOutside,loan.executable,loan.platform⟩
  · rw [input,pos.ptr,size]
    exact read.valid
  · rw [output,pos.cursor,result,data]
    exact write.valid
  · rw [output,pos.cursor,result,data]
    exact endOK

theorem FieldPosition.run (pos : FieldPosition state work x sk i e part s m)
    (loan : FieldWindow layout p base state work s) (ram : layout.Agrees s m) :
    let after := m.writeBytes (work + BitVec.ofNat 64 (part.prefix x i e).length) (field (part.contents e))
    ∃ t trace, EncodedField p base (part.contents e) s t trace ∧ layout.Agrees t after ∧
      StateInput after state x sk ∧ Buffer after work (part.prefix x i e ++ field (part.contents e)) ∧
      t.regs.get? .x10 = some (work + BitVec.ofNat 64 (part.prefix x i e ++ field (part.contents e)).length) ∧
      t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  obtain ⟨size,room,_⟩ := pos.iteration.part part
  obtain ⟨t,trace,done⟩ := encode_field (pos.entry loan ram) (pos.bytes loan ram) (by omega)
  have exclusive : Exclusive layout (work + BitVec.ofNat 64 (part.prefix x i e).length)
      (field (part.contents e)).length := by
    intro j fit q seen
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact loan.exclusive _ (by omega) q seen
  obtain ⟨ram',buf⟩ := done.project ram loan.mapping pos.prior (by omega) pos.cursor exclusive
  have regs := done.restored.2.2.2.protectedRegisters
  refine ⟨t,trace,done,ram',pos.table.keep (loan.toSpace.kept _ _ _ (by omega)),buf,?_,
    regs .x9 rfl,regs .x18 rfl,regs .x19 rfl,regs .x20 rfl⟩
  rw [done.cursor,pos.cursor,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]

end Discv5.RecordBuild.RISCV64
