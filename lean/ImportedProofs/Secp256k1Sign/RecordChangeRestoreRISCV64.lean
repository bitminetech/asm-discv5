import ImportedProofs.Secp256k1Sign.RecordChangeUndoRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeOpenRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCallRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackRISCV64
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.RecordChange.RISCV64.Recovery

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000


def target (base : Addr) := base + relative .restore
def root (s : CPU) := s.reg 18
def buffer (s : CPU) := s.reg 19
def origin (s : CPU) : Region := ⟨buffer s,1544⟩
def dest (s : CPU) : Region := ⟨root s + 496,1544⟩

structure Grant (layout : TranslatedMemory) (p : Placement) (base : Addr) (s : CPU)
    (m : RegisterMachine) : Prop where
  ip : s.pc = base + 138
  mapped : VirtualState layout m (toRestore base s)
  physical : ∀ a, p.physical a = layout.backing a
  visible : ∀ i < 2096, layout.observed (root s + BitVec.ofNat 64 i)
  backup : ∀ i < 1544, layout.observed (buffer s + BitVec.ofNat 64 i)
  unique : ∀ i < 2096, ∀ j < 2096, p.physical (root s + BitVec.ofNat 64 i) =
    p.physical (root s + BitVec.ofNat 64 j) → i = j
  loaded : CodeLoaded p (target base) m
  text : (codeRegion (target base)).Valid
  src : (origin s).Valid
  dst : (dest s).Valid
  buffers : (origin s).Disjoint (dest s)
  dataOnly : (codeRegion (target base)).Disjoint (dest s)
  aligned : (target base).toNat % 4 = 0
  stack : (s.reg 2).toNat % 16 = 0
  back : Sail.BitVec.access (base + 152) 0 = 0#1
  resume : p.executable (base + 152)
  outside : ¬(codeRegion (target base)).Contains (base + 152)
  ram : LinuxBoundary p m (codeRegion (target base)) (origin s) (dest s)

variable {layout : TranslatedMemory} {p : Placement} {s : CPU} {m n : RegisterMachine} {base : Addr}

structure Ready (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  pc : m.regs.get? .PC = some (target base)
  stack : m.regs.get? .x2 = some (s.reg 2)
  dst : m.regs.get? .x10 = some (root s + 496)
  src : m.regs.get? .x11 = some (buffer s)
  length : m.regs.get? .x12 = some 1544
  back : m.regs.get? .x1 = some (base + 152)

theorem ready (g : Grant layout p base s m) : Ready base s m := by
  obtain ⟨ip,link,dst,src,len,sp,_⟩ := enter_restore g.ip
  have one := g.mapped.regs.gprs 1
  have two := g.mapped.regs.gprs 2
  have ten := g.mapped.regs.gprs 10
  have eleven := g.mapped.regs.gprs 11
  have twelve := g.mapped.regs.gprs 12
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq,dst] at ten
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,src] at eleven
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq,len] at twelve
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id,id_eq,sp] at two
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq,link] at one
  exact ⟨g.mapped.regs.pc.trans (congrArg some ip),two,ten,eleven,twelve,one⟩

theorem Ready.entry (h : Ready base s m) (g : Grant layout p base s m) :
    Entry p (target base) m := by
  have src : input m = origin s := by rw [input,sourcePointer,count,h.src,h.length]; rfl
  have dst : output m = dest s := by rw [output,pointer,count,h.dst,h.length]; rfl
  have ra : link m = base + 152 := by rw [link,h.back];rfl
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

def Restored (p : Placement) (base : Addr) (s : CPU) (m n : RegisterMachine)
    (tr : List Copy.RISCV64.Access) : Prop :=
  Copied p (target base) m n tr ∧ n.regs.get? .PC = some (base + 152) ∧
    n.regs.get? .x2 = some (s.reg 2) ∧ Kept m n ∧
    Restore (window s.mem.read8 (root s)) (window s.mem.read8 (buffer s))
      (window (virtualMemory p n) (root s))

theorem restored {tr : List Copy.RISCV64.Access} (g : Grant layout p base s m)
    (run : Copied p (target base) m n tr) : Restored p base s m n tr := by
  have h := ready g
  obtain ⟨regs,sp,pc⟩ := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ (h.entry g) run.1
  rw [link,h.back,Option.getD_some] at pc
  refine ⟨run,pc,sp.trans h.stack,regs,?_⟩
  have transfer := run.2.2
  rw [pointer,sourcePointer,h.dst,h.src,Option.getD_some,Option.getD_some] at transfer
  have restore := transfer.restore g.unique
  have same (a : Addr) (visible : layout.observed a) : virtualMemory p m a = s.mem.read8 a := by
    unfold virtualMemory
    rw [g.physical]
    exact (g.mapped.ram a visible).trans
      (congrArg (fun mem : Memory => mem.read8 a) (enter_restore g.ip).2.2.2.2.2.2)
  intro i hi
  rw [restore i hi]
  split
  · exact same _ (g.backup _ (by omega))
  · exact same _ (g.visible i hi)

theorem restore_pair {other : TranslatedMemory} {u : CPU} {k : RegisterMachine}
    (left : Grant layout p base s m) (right : Grant other p base u k)
    (stack : s.reg 2 = u.reg 2) (scratch : buffer s = buffer u) (state : root s = root u) :
    ∃ t v tr, Restored p base s m t tr ∧ Restored p base u k v tr := by
  have a := ready left
  have b := ready right
  have eq : SamePublic m k := by
    constructor <;> simp only [pointer,sourcePointer,count,link,a.dst,b.dst,a.src,b.src,a.length,
      b.length,a.stack,b.stack,a.back,b.back,stack,scratch,state]
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) (b.entry right) eq
    (by rw [count,a.length];rfl) (by rw [count,b.length];rfl)
  exact ⟨t,v,tr,restored left one,restored right two⟩

theorem Restored.finish {x : Input} {req : Request} {sk : Vector UInt8 32}
    {before saved : StateBytes} {key : Fn} {used : Nat} {tr : List Copy.RISCV64.Access}
    (done : Restored p base s m n tr)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (keptCopy : ∀ i < 1544, window s.mem.read8 (buffer s) i = saved i)
    (bad : Rejection x req sk before saved (window s.mem.read8 (root s))) :
    Outcome x req sk key before (window (virtualMemory p n) (root s)) used none :=
  (bad.move (fun _ _ => rfl) keptCopy).finish ordered val done.2.2.2.2

end Discv5.RecordChange.RISCV64.Recovery
