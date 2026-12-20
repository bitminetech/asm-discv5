import ImportedProofs.Secp256k1Sign.RecordChangeOpenARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackARM64
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

def rootPtr (s : State) := s.mem.read64 (s.readReg64 .x0 + 8)
def tmpPtr (s : State) := s.readReg64 .x0 + 11016
def copyPC (s : State) := s.pc - BitVec.ofNat 64 (distance .save)
def saveCall (s : State) := runDecoded [branch .save] (runDecoded prepare s)

structure SaveGrant (s : State) : Prop where
  live : s.status = .Running
  frame : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s
  header : (frameMem s 96).canRead (s.readReg64 .x0 + 8) 8 = true
  offHeader : ∀ j : Fin 8, 96 ≤ (s.readReg64 .x0 + 8 + BitVec.ofNat 64 j.val - (s.sp - 96)).toNat
  offState : ∀ i < 2096, 96 ≤ (rootPtr s + BitVec.ofNat 64 i - (s.sp - 96)).toNat
  loaded : ImageLoaded (copyPC s) (frameMem s 96)
  outside : ¬Within (copyPC s) 48 (s.pc + 64)
  writable : (frameMem s 96).canWrite (tmpPtr s) 1544 = true
  readable : (frameMem s 96).canRead (rootPtr s + 496) 1544 = true
  dataOnly : ∀ a, Within (copyPC s) 48 a → ¬Within (tmpPtr s) 1544 a
  apart : ∀ a, Within (rootPtr s) 2096 a → ¬Within (tmpPtr s) 1544 a
  text : Region.Valid ⟨copyPC s,48⟩
  src : Region.Valid ⟨rootPtr s + 496,1544⟩
  dst : Region.Valid ⟨tmpPtr s,1544⟩
  aligned : (s.sp - 96).toNat % 16 = 0
  back : (s.pc + 64).toNat % 4 = 0
  resume : (frameMem s 96).canExec (s.pc + 64) 4 = true

structure AtSave (s q : State) : Prop where
  pc : q.pc = copyPC s
  stack : q.sp = s.sp - 96
  dst : destination q = tmpPtr s
  src : source q = rootPtr s + 496
  length : size q = 1544
  back : continuation q = s.pc + 64
  memory : q.mem = frameMem s 96
  live : q.status = .Running

variable {s q t : State}

theorem Opened.at_save (h : Opened s q) (g : SaveGrant s) :
    AtSave s (runDecoded [branch .save] q) := by
  have kept : (frameMem s 96).read64 (s.readReg64 .x0 + 8) = rootPtr s :=
    read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ 12 _ (g.offHeader j))
  rw [call_effect .save s.pc q h.pc]
  refine ⟨rfl,h.stack,h.dst.trans h.temporary,?_,?_,?_,h.memory,h.live.trans g.live⟩
  · change q.readReg64 .x1 = _
    rw [h.src,h.state,h.memory,kept]
  · change (q.readReg64 .x2).toNat = _
    rw [h.len]; rfl
  · change q.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl

theorem at_save (g : SaveGrant s) : AtSave s (saveCall s) :=
  (open_frame s g.frame g.header).at_save g

theorem AtSave.entry (atCall : AtSave s q) (g : SaveGrant s) : Entry q := by
  have apart (a : Address) (h : Within (rootPtr s + 496) 1544 a) : ¬Within (tmpPtr s) 1544 a := by
    obtain ⟨i,hi,rfl⟩ := h
    exact g.apart _ ⟨496 + i,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl⟩
  have dst := atCall.dst
  have src := atCall.src
  unfold destination at dst
  unfold source at src
  refine ⟨⟨⟨?_,atCall.live,?_⟩,rfl,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [atCall.pc,atCall.memory]; exact g.loaded
  · rw [atCall.pc,atCall.back]; exact g.outside
  · rw [atCall.memory,atCall.length,dst]; exact g.writable
  · rw [atCall.memory,atCall.length,src]; exact g.readable
  · rw [atCall.pc,atCall.length,dst]; exact g.dataOnly
  · rw [atCall.length,src,dst]; exact apart
  · rw [atCall.pc]; exact g.text
  · rw [atCall.length,atCall.src]; exact g.src
  · rw [atCall.length,atCall.dst]; exact g.dst
  · rw [atCall.stack]; exact g.aligned
  · rw [atCall.back]; exact g.back
  · rw [atCall.memory,atCall.back]; exact g.resume

theorem AtSave.snapshot {tr : List Observation} (atCall : AtSave s q) (g : SaveGrant s)
    (copy : Copied q t tr) :
    Snapshot (window s.mem.read8 (rootPtr s)) (window t.mem.read8 (tmpPtr s)) ∧
    Same (window t.mem.read8 (rootPtr s)) (window s.mem.read8 (rootPtr s)) := by
  have transfer := copy.2.2
  rw [atCall.dst,atCall.src,atCall.memory] at transfer
  have clean (i : Nat) (hi : i < 2096) :
      window (frameMem s 96).read8 (rootPtr s) i = window s.mem.read8 (rootPtr s) i :=
    read8_of_cell _ (writeWords_outside _ _ _ 12 _ (g.offState i hi))
  obtain ⟨save,frame⟩ := transfer.snapshot (fun i hi j hj eq =>
    g.apart _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩)
  exact ⟨fun i hi => (save i hi).trans (clean _ (by omega)),
    fun i hi => (frame i hi).trans (clean i hi)⟩

def Saved (s t : State) (tr : List Observation) : Prop :=
  Copied (saveCall s) t tr ∧ t.pc = s.pc + 64 ∧ kept t = kept (saveCall s) ∧
    Snapshot (window s.mem.read8 (rootPtr s)) (window t.mem.read8 (tmpPtr s)) ∧
    Same (window t.mem.read8 (rootPtr s)) (window s.mem.read8 (rootPtr s))

theorem saved {tr : List Observation} (g : SaveGrant s) (run : Copied (saveCall s) t tr) :
    Saved s t tr := by
  have atCall := at_save g
  obtain ⟨pc,regs⟩ := _root_.ARM64.discv5_copy.equal.abi _ _ _ (atCall.entry g) run.1
  exact ⟨run,pc.trans atCall.back,regs,atCall.snapshot g run⟩

theorem save_pair {u : State} (left : SaveGrant s) (right : SaveGrant u)
    (pc : s.pc = u.pc) (stack : s.sp = u.sp) (scratch : s.readReg64 .x0 = u.readReg64 .x0)
    (root : rootPtr s = rootPtr u) : ∃ t v tr, Saved s t tr ∧ Saved u v tr := by
  have a := at_save left
  have b := at_save right
  have eq : PublicEq (saveCall s) (saveCall u) := by
    constructor <;> simp only [a.pc,b.pc,a.dst,b.dst,a.src,b.src,a.length,b.length,
      a.stack,b.stack,a.back,b.back,copyPC,tmpPtr,pc,stack,scratch,root]
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) (b.entry right) eq a.length b.length
  exact ⟨t,v,tr,saved left one,saved right two⟩

end Discv5.RecordChange.ARM64
