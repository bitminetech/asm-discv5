import ImportedProofs.Secp256k1Sign.RecordResumeRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (LinuxBoundary textRegion CodeLoaded source inputValue pointer link
  input output result dataBytes)

set_option maxRecDepth 36000
set_option maxHeartbeats 2400000

def bytePC (l : LinkLayout) := linkedAddress l + relative l .key
def resume (l : LinkLayout) (part : Part) := linkedAddress l + BitVec.ofNat 64 (argsOffset part) + 12

theorem field_geometry (l : LinkLayout) (part : Part) :
    (textRegion (bytePC l)).Valid ∧ (bytePC l).toNat % 4 = 0 ∧
    (resume l part).toNat % 2 = 0 ∧ ¬(textRegion (bytePC l)).Contains (resume l part) := by
  cases l <;> cases part <;> simp only [Region.Valid,Region.Contains] <;> decide +kernel

structure LoopGrant (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Addr) : Prop extends Space state work where
  aligned : (work - 112).toNat % 16 = 0
  mapping : ∀ q, p.physical q = layout.backing q
  observed : ∀ q, (⟨state,2096⟩ : Region).Contains q → layout.observed q
  exclusive : Exclusive layout work 2112
  resumeExec : ∀ part, p.executable (resume l part)

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {s : RegisterMachine} {v t : CPU} {x : Input} {sk : Vector UInt8 32} {i : Nat}
  {e : EntrySet.Entry} {part : Part}

theorem restrict_field {text wholeIn wholeOut src dst : Region}
    (ram : LinuxBoundary p s text wholeIn wholeOut)
    (source : Slice wholeIn src) (target : Slice wholeOut dst) :
    LinuxBoundary p s text src dst := by
  refine ⟨ram.user,ram.profile,ram.fetchRAM,?_,?_,ram.dataProfile,?_,ram.execGrant,?_,?_,
    ram.codeOrdinary,?_,?_,?_,?_,?_⟩
  · exact fun q k f a h => ram.readRAM q k f a (source.contained a h)
  · exact fun q k f a h => ram.addressUnmasked q k f a (source.contained a h)
  · exact fun q k f a h => ram.storeRAM q k f a (target.contained a h)
  · exact fun a h => ram.readGrant a (source.contained a h)
  · exact fun a h => ram.writeGrant a (target.contained a h)
  · exact fun a h => ram.sourceOrdinary a (source.contained a h)
  · exact fun a h => ram.outputOrdinary a (target.contained a h)
  · exact fun a b h k => ram.disjoint a b h (target.contained b k)
  · exact fun a b h k => ram.separateSource a b (source.contained a h) (target.contained b k)
  · exact fun a b h k => ram.distinct a b (target.contained a h) (target.contained b k)

theorem LoopGrant.loan (grant : LoopGrant layout p l state work)
    (pos : FieldPosition state work x sk i e part s t.mem)
    (view : VirtualState layout s t)
    (ram : LinuxBoundary p s (textRegion (bytePC l)) ⟨state,2096⟩ ⟨work,2112⟩) :
    LinuxBoundary p s (textRegion (bytePC l)) (input s) (output p s) := by
  obtain ⟨src,dst,_⟩ := grant.toSpace.field_regions pos.iteration part
  have size := pos.size.trans (pos.table.part pos.iteration part).1
  have bytes : dataBytes p s = (part.contents e).map UInt8.toBitVec := by
    apply part_bytes part pos.table pos.iteration pos.ptr pos.size
    intro j fit
    let q := part.dataAddress (location state i) + BitVec.ofNat 64 j
    have observed := grant.observed q (src.contained _ (offset_in src.valid fit))
    change (s.mem[(p.physical q).toNat]?).getD 0 = _
    rw [grant.mapping]
    exact view.ram q observed
  apply restrict_field ram
  · rw [input,pos.ptr,size];exact src
  · rw [output,pos.cursor,result,bytes];exact dst

theorem LoopGrant.window (grant : LoopGrant layout p l state work)
    (pos : FieldPosition state work x sk i e part s t.mem) (view : VirtualState layout s t)
    (prep : FieldArgs l part v t)
    (pc : v.pc = linkedAddress l + BitVec.ofNat 64 (argsOffset part))
    (sp : v.reg 2 = work - 112)
    (code : CodeLoaded p (bytePC l) s)
    (ram : LinuxBoundary p s (textRegion (bytePC l)) ⟨state,2096⟩ ⟨work,2112⟩) :
    FieldWindow layout p (bytePC l) state work s := by
  have dst := view.regs.gprs 10
  have src := view.regs.gprs 11
  have len := view.regs.gprs 12
  have stack := view.regs.gprs 2
  have back := view.regs.gprs 1
  rw [show readGpr s 10 = (s.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at dst
  rw [show readGpr s 11 = (s.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at src
  rw [show readGpr s 12 = (s.regs.get? .x12).map id from rfl, Option.map_id, id_eq] at len
  rw [show readGpr s 2 = (s.regs.get? .x2).map id from rfl, Option.map_id, id_eq,prep.stack,sp] at stack
  rw [show readGpr s 1 = (s.regs.get? .x1).map id from rfl, Option.map_id, id_eq,prep.link,pc] at back
  have ret : link s = resume l part := by rw [link,back];rfl
  have jump : t.pc = bytePC l := by rw [prep.pc];cases part <;> rfl
  obtain ⟨fit,aligned,even,outside⟩ := field_geometry l part
  refine ⟨grant.toSpace,view.regs.pc.trans (congrArg some jump),aligned,fit,code,grant.mapping,
    grant.observed,grant.exclusive,?_,?_,?_,⟨_,stack,grant.aligned⟩,?_,ret.symm ▸ even,
    ret.symm ▸ outside,ret.symm ▸ grant.resumeExec part,grant.loan pos view ram⟩
  · rw [pointer,dst];rfl
  · rw [source,src];rfl
  · rw [inputValue,len];rfl
  · rw [link,back];rfl

end Discv5.RecordBuild.RISCV64
