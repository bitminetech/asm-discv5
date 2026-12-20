import ImportedProofs.Secp256k1Sign.RecordChangeOpenRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCallRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackRISCV64
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

def rootPtr (s : CPU) := s.mem.read64 (s.reg 10 + 8)
def tmpPtr (s : CPU) := s.reg 10 + 11016
def copyPC (s : CPU) := s.pc + relative .save
def saveCall (s : CPU) := entryState .save s.pc (openedState s)
def srcLoan (s : CPU) : Region := ⟨rootPtr s + 496,1544⟩
def dstLoan (s : CPU) : Region := ⟨tmpPtr s,1544⟩

def Outside (s : CPU) (a : Addr) := ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i

theorem preserved (s : CPU) (a : Addr) (off : Outside s a) :
    (openedState s).mem.read8 a = s.mem.read8 a := by
  have keep (rs : List (Reg × Nat)) (m : Memory) (fits : ∀ r ∈ rs, r.2 < 13) :
      (rs.foldl (fun mem (r,i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i*8))
        (s.reg r)) m).read8 a = m.read8 a := by
    induction rs generalizing m with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (fun q h => fits q (List.mem_cons_of_mem _ h))]
      apply read8_write64_outside_ne
      intro j
      have bound := fits r (by simp)
      simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using off (r.2*8+j.val) (by omega)
  rw [(open_frame s).memory,saveFrame]
  exact keep _ _ (by decide +kernel)

structure SaveGrant (layout : TranslatedMemory) (p : Placement) (s : CPU)
    (m : RegisterMachine) : Prop where
  mapped : VirtualState layout m (saveCall s)
  physical : ∀ a, p.physical a = layout.backing a
  visible : ∀ i < 2096, layout.observed (rootPtr s + BitVec.ofNat 64 i)
  offHeader : ∀ j : Fin 8, Outside s (s.reg 10 + 8 + BitVec.ofNat 64 j.val)
  offState : ∀ i < 2096, Outside s (rootPtr s + BitVec.ofNat 64 i)
  apart : ∀ i < 2096, ∀ j < 1544, p.physical (rootPtr s + BitVec.ofNat 64 i) ≠
    p.physical (tmpPtr s + BitVec.ofNat 64 j)
  loaded : CodeLoaded p (copyPC s) m
  text : (codeRegion (copyPC s)).Valid
  src : (srcLoan s).Valid
  dst : (dstLoan s).Valid
  buffers : (srcLoan s).Disjoint (dstLoan s)
  dataOnly : (codeRegion (copyPC s)).Disjoint (dstLoan s)
  aligned : (copyPC s).toNat % 4 = 0
  stack : (frameSP s).toNat % 16 = 0
  back : Sail.BitVec.access (s.pc + 60) 0 = 0#1
  resume : p.executable (s.pc + 60)
  outside : ¬(codeRegion (copyPC s)).Contains (s.pc + 60)
  ram : LinuxBoundary p m (codeRegion (copyPC s)) (srcLoan s) (dstLoan s)

variable {layout : TranslatedMemory} {p : Placement} {s : CPU} {m n : RegisterMachine}

structure AtSave (s : CPU) (m : RegisterMachine) : Prop where
  pc : m.regs.get? .PC = some (copyPC s)
  stack : m.regs.get? .x2 = some (frameSP s)
  dst : m.regs.get? .x10 = some (tmpPtr s)
  src : m.regs.get? .x11 = some (rootPtr s + 496)
  length : m.regs.get? .x12 = some 1544
  back : m.regs.get? .x1 = some (s.pc + 60)

theorem at_save (g : SaveGrant layout p s m) : AtSave s m := by
  have h := open_frame s
  have kept : (openedState s).mem.read64 (s.reg 10 + 8) = rootPtr s := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    exact fun j => preserved s _ (g.offHeader j)
  have reg (r : Reg) (ne : r ≠ 1#5) (nz : r ≠ 0#5) :
      readGpr m r = some ((openedState s).reg r) := by
    rw [g.mapped.regs.gprs]
    simp [saveCall,entryState,CPU.reg,CPU.put,nz,show 1 ≠ r.toNat from
      fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)]
  have one := g.mapped.regs.gprs 1
  have two := reg 2 (by decide) (by decide)
  have ten := reg 10 (by decide) (by decide)
  have eleven := reg 11 (by decide) (by decide)
  have twelve := reg 12 (by decide) (by decide)
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq,h.dst,h.temporary] at ten
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,h.src,h.state,kept] at eleven
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq,h.len] at twelve
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id,id_eq,h.stack] at two
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq] at one
  refine ⟨g.mapped.regs.pc,two,ten,eleven,twelve,one.trans ?_⟩
  simp [saveCall,entryState,CPU.advance,CPU.reg,CPU.put,h.pc,BitVec.add_assoc]

theorem AtSave.entry (h : AtSave s m) (g : SaveGrant layout p s m) :
    Entry p (copyPC s) m := by
  have src : input m = srcLoan s := by rw [input,sourcePointer,count,h.src,h.length]; rfl
  have dst : output m = dstLoan s := by rw [output,pointer,count,h.dst,h.length]; rfl
  have ra : link m = s.pc + 60 := by rw [link,h.back];rfl
  refine ⟨g.loaded,h.pc,?_,?_,?_,?_,g.text,?_,?_,?_,?_,g.aligned,⟨_,h.stack,g.stack⟩,?_,?_,?_,?_⟩
  · rw [pointer,h.dst];rfl
  · rw [sourcePointer,h.src];rfl
  · rw [count,h.length];rfl
  · rw [link,h.back];rfl
  · rw [src]; exact g.src
  · rw [src,dst]; exact g.buffers
  · rw [dst]; exact g.dst
  · rw [dst]; exact g.dataOnly
  · rw [ra]; exact g.back
  · rw [ra]; exact g.resume
  · rw [ra]; exact g.outside
  · rw [src,dst]; exact g.ram

private theorem call_mem (s : CPU) (base : Addr) :
    (entryState .save base s).mem = s.mem := by simp [entryState,CPU.put]

private theorem prior {q : CPU} (map : VirtualState layout m q) (a : Addr)
    (physical : p.physical a = layout.backing a)
    (visible : layout.observed a) :
    virtualMemory p m a = q.mem.read8 a := by
  unfold virtualMemory
  rewrite [physical]
  exact map.ram a visible

private theorem before_call {q : CPU} (base a : Addr)
    (map : VirtualState layout m (entryState .save base q))
    (physical : p.physical a = layout.backing a) (visible : layout.observed a) :
    virtualMemory p m a = q.mem.read8 a :=
  (prior map a physical visible).trans (congrArg (fun mem : Memory => mem.read8 a) (call_mem q base))

private theorem clean_state (g : SaveGrant layout p s m) (i : Nat) (hi : i < 2096) :
    window (virtualMemory p m) (rootPtr s) i = window s.mem.read8 (rootPtr s) i :=
  Eq.trans (before_call (q := openedState s) s.pc _ g.mapped (g.physical _) (g.visible i hi))
    (preserved s _ (g.offState i hi))

theorem AtSave.snapshot {tr : List Copy.RISCV64.Access} (h : AtSave s m) (g : SaveGrant layout p s m)
    (copy : Copied p (copyPC s) m n tr) :
    Snapshot (window s.mem.read8 (rootPtr s)) (window (virtualMemory p n) (tmpPtr s)) ∧
    Same (window (virtualMemory p n) (rootPtr s)) (window s.mem.read8 (rootPtr s)) := by
  have transfer := copy.2.2
  have dst : pointer m = tmpPtr s := by rw [pointer,h.dst];rfl
  have src : sourcePointer m = rootPtr s + 496 := by rw [sourcePointer,h.src];rfl
  rw [dst,src] at transfer
  have clean := clean_state g
  obtain ⟨save,frame⟩ := transfer.snapshot g.apart
  exact ⟨fun i hi => (save i hi).trans (clean _ (by omega)),
    fun i hi => (frame i hi).trans (clean i hi)⟩

def Saved (p : Placement) (s : CPU) (m n : RegisterMachine) (tr : List Copy.RISCV64.Access) : Prop :=
  Copied p (copyPC s) m n tr ∧ n.regs.get? .PC = some (s.pc + 60) ∧
    n.regs.get? .x2 = some (frameSP s) ∧ Kept m n ∧
    Snapshot (window s.mem.read8 (rootPtr s)) (window (virtualMemory p n) (tmpPtr s)) ∧
    Same (window (virtualMemory p n) (rootPtr s)) (window s.mem.read8 (rootPtr s))

theorem saved {tr : List Copy.RISCV64.Access} (g : SaveGrant layout p s m)
    (run : Copied p (copyPC s) m n tr) : Saved p s m n tr := by
  have h := at_save g
  obtain ⟨regs,sp,pc⟩ := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ (h.entry g) run.1
  rw [link,h.back,Option.getD_some] at pc
  exact ⟨run,pc,sp.trans h.stack,regs,h.snapshot g run⟩

theorem save_pair {other : TranslatedMemory} {u : CPU} {k : RegisterMachine}
    (left : SaveGrant layout p s m) (right : SaveGrant other p u k)
    (pc : s.pc = u.pc) (stack : s.reg 2 = u.reg 2) (scratch : s.reg 10 = u.reg 10)
    (root : rootPtr s = rootPtr u) :
    ∃ t v tr, Saved p s m t tr ∧ Saved p u k v tr := by
  have a := at_save left
  have b := at_save right
  have eq : SamePublic m k := by
    constructor <;> simp only [pointer,sourcePointer,count,link,a.dst,b.dst,a.src,b.src,a.length,
      b.length,a.stack,b.stack,a.back,b.back,frameSP,tmpPtr,pc,stack,scratch,root]
  have base : copyPC s = copyPC u := by rw [copyPC,copyPC,pc]
  have entry := b.entry right
  rw [← base] at entry
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) entry eq
    (by rw [count,a.length];rfl) (by rw [count,b.length];rfl)
  rw [base] at two
  exact ⟨t,v,tr,saved left one,saved right two⟩

end Discv5.RecordChange.RISCV64
