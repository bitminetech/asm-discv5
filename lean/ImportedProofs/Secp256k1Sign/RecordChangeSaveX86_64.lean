import ImportedProofs.Secp256k1Sign.RecordChangeOpenX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackX86_64
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute

def rootPtr (s : Cpu) := s.mem.readSize .q (s.regs.rdi + 8)
def tmpPtr (s : Cpu) := s.regs.rdi + 11016
def copyPC (s : Cpu) := s.rip - BitVec.ofNat 64 (distance .save)
def saveCall (s : Cpu) := step (branch .save) (execute prepare s)
def pushed (s : Cpu) := (pushedMemory s 6).writeSize .q (s.regs.rsp - 64) (s.rip + 51)
def copyText (s : Cpu) : Region := ⟨copyPC s,Copy.Image.x86_64.length⟩
def loan (s : Cpu) : Region := ⟨tmpPtr s,1544⟩
def input (s : Cpu) : Region := ⟨rootPtr s + 496,1544⟩
def link (s : Cpu) : Region := ⟨s.regs.rsp - 64,8⟩

structure SaveGrant (g : Grants) (s : Cpu) : Prop where
  live : s.ms = none
  forward : s.flags.df = false
  target : canonical (copyPC s) = true
  offHeader : ∀ j : Fin 8, 48 ≤ (s.regs.rdi + 8 + BitVec.ofNat 64 j.val - savedBase s).toNat
  offState : ∀ i < 2096, let a := rootPtr s + BitVec.ofNat 64 i
    48 ≤ (a - savedBase s).toNat ∧ 8 ≤ (a - (s.regs.rsp - 64)).toNat
  apart : ∀ i < 2096, ∀ j < 1544,
    rootPtr s + BitVec.ofNat 64 i ≠ tmpPtr s + BitVec.ofNat 64 j
  loaded : ImageLoaded (copyPC s) (pushed s)
  text : (copyText s).Valid
  src : (input s).Valid
  dst : (loan s).Valid
  slot : (link s).Valid
  buffers : (input s).Disjoint (loan s)
  dataOnly : (copyText s).Disjoint (loan s)
  offStack : (link s).Disjoint (loan s)
  aligned : (s.regs.rsp - 64).toNat % 16 = 8
  canonicalBack : canonical (s.rip + 51) = true
  back : ¬(copyText s).Contains (s.rip + 51)
  resume : g.executable (s.rip + 51)
  codeGrant : ∀ a, (copyText s).Contains a → g.executable a
  sourceGrant : ∀ a, (input s).Contains a → g.readable a
  stackGrant : ∀ a, (link s).Contains a → g.readable a
  destinationGrant : ∀ a, (loan s).Contains a → g.writable a

structure AtSave (s q : Cpu) : Prop where
  pc : q.rip = copyPC s
  stack : q.regs.rsp = s.regs.rsp - 64
  dst : q.regs.rdi = tmpPtr s
  src : q.regs.rsi = rootPtr s + 496
  length : q.regs.rdx = 1544
  back : continuation q = s.rip + 51
  memory : q.mem = pushed s
  live : q.ms = none
  forward : q.flags.df = false

variable {s q t : Cpu} {g : Grants}

theorem Opened.at_save (h : Opened s q) (a : SaveGrant g s) :
    AtSave s (step (branch .save) q) := by
  have kept : (pushedMemory s 6).readSize .q (s.regs.rdi + 8) = rootPtr s := by
    rw [rootPtr,byteView_read64,byteView_read64,← frame_saved_memory .entry]
    apply read64_eq_of_cells
    intro j
    have keep := frame_saved_outside .entry s _ (a.offHeader j)
    simp only [Crypto.X86_64.byteView,Arm64.Memory.ofFn,keep]
  have sp : q.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [h.stack,BitVec.sub_sub]; rfl
  rw [call_effect .save s.rip q h.live h.pc a.target]
  refine ⟨rfl,sp,h.dst.trans h.temporary,?_,h.len,?_,?_,h.live,h.direction.trans a.forward⟩
  · change q.regs.get .rsi = _
    rw [h.src,h.state,h.memory]
    exact congrArg (· + 496) kept
  · change (q.mem.writeSize .q (q.regs.get .rsp - 8#64) (s.rip + 51)).readSize .q
      (q.regs.get .rsp - 8#64) = _
    rw [read64_write64]
  · unfold enter
    simp only [h.memory,sp]
    rfl

theorem at_save (a : SaveGrant g s) : AtSave s (saveCall s) := (open_frame s a.live).at_save a

theorem AtSave.entry (h : AtSave s q) (a : SaveGrant g s) : Entry g q := by
  have codeEq : code q = copyText s := by rw [code,h.pc]; rfl
  have src : source q = input s := by rw [source,h.src,h.length]; rfl
  have dst : destination q = loan s := by rw [destination,h.dst,h.length]; rfl
  have slot : Copy.X86_64.stack q = link s := by rw [Copy.X86_64.stack,h.stack]; rfl
  refine ⟨?_,h.live,h.forward,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.pc,h.memory]; exact a.loaded
  · rw [codeEq]; exact a.text
  · rw [src]; exact a.src
  · rw [dst]; exact a.dst
  · rw [slot]; exact a.slot
  · rw [src,dst]; exact a.buffers
  · rw [codeEq,dst]; exact a.dataOnly
  · rw [slot,dst]; exact a.offStack
  · rw [h.stack]; exact a.aligned
  · rw [h.back]; exact a.canonicalBack
  · rw [codeEq,h.back]; exact a.back
  · rw [h.back]; exact a.resume
  · rw [codeEq]; exact a.codeGrant
  · rw [src]; exact a.sourceGrant
  · rw [slot]; exact a.stackGrant
  · rw [dst]; exact a.destinationGrant

theorem AtSave.snapshot {tr : List Observation} (h : AtSave s q) (a : SaveGrant g s)
    (copy : Copied q t tr) :
    Snapshot (window s.mem.read (rootPtr s)) (window t.mem.read (tmpPtr s)) ∧
    Same (window t.mem.read (rootPtr s)) (window s.mem.read (rootPtr s)) := by
  have transfer := copy.2.2
  rw [h.dst,h.src,h.memory] at transfer
  have clean (i : Nat) (hi : i < 2096) :
      window (pushed s).read (rootPtr s) i = window s.mem.read (rootPtr s) i := by
    rw [window,pushed,store64_outside _ _ _ _ (a.offState i hi).2,← frame_saved_memory .entry]
    exact frame_saved_outside .entry s _ (a.offState i hi).1
  obtain ⟨save,frame⟩ := transfer.snapshot a.apart
  exact ⟨fun i hi => (save i hi).trans (clean _ (by omega)),
    fun i hi => (frame i hi).trans (clean i hi)⟩

def Saved (s t : Cpu) (tr : List Observation) : Prop :=
  Copied (saveCall s) t tr ∧ t.rip = s.rip + 51 ∧ t.regs.rsp = s.regs.rsp - 56 ∧
    kept t = kept (saveCall s) ∧
    Snapshot (window s.mem.read (rootPtr s)) (window t.mem.read (tmpPtr s)) ∧
    Same (window t.mem.read (rootPtr s)) (window s.mem.read (rootPtr s))

theorem saved {tr : List Observation} (a : SaveGrant g s) (run : Copied (saveCall s) t tr) :
    Saved s t tr := by
  have h := at_save a
  obtain ⟨regs,sp,pc⟩ := _root_.X86_64.discv5_copy.equal.abi _ _ _ _ (h.entry a) run.1
  refine ⟨run,pc.trans h.back,?_,regs,h.snapshot a run⟩
  rw [sp,h.stack]
  bv_omega

theorem save_pair {u : Cpu} {k : Grants} (left : SaveGrant g s) (right : SaveGrant k u)
    (pc : s.rip = u.rip) (stack : s.regs.rsp = u.regs.rsp) (scratch : s.regs.rdi = u.regs.rdi)
    (root : rootPtr s = rootPtr u) : ∃ t v tr, Saved s t tr ∧ Saved u v tr := by
  have a := at_save left
  have b := at_save right
  have eq : PublicEq (saveCall s) (saveCall u) := by
    constructor <;> simp only [a.pc,b.pc,a.dst,b.dst,a.src,b.src,a.length,b.length,
      a.stack,b.stack,a.back,b.back,copyPC,tmpPtr,pc,stack,scratch,root]
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) (b.entry right) eq
    (by rw [a.length];rfl) (by rw [b.length];rfl)
  exact ⟨t,v,tr,saved left one,saved right two⟩

end Discv5.RecordChange.X86_64
