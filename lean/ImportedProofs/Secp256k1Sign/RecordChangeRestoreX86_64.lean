import ImportedProofs.Secp256k1Sign.RecordChangeUndoX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeOpenX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackX86_64
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

namespace Discv5.RecordChange.X86_64.Recovery

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.Poly1305.X86_64 (move_effect)

def target (base : Val) := base - BitVec.ofNat 64 (distance .restore)
def root (s : Cpu) := s.regs.rbp
def buffer (s : Cpu) := s.regs.r12
def textRegion (base : Val) : Region := ⟨target base,Copy.Image.x86_64.length⟩
def origin (s : Cpu) : Region := ⟨buffer s,1544⟩
def dest (s : Cpu) : Region := ⟨root s + 496,1544⟩
def slotRegion (s : Cpu) : Region := ⟨s.regs.rsp - 8,8⟩
def pushed (base : Val) (s : Cpu) := s.mem.writeSize .q (s.regs.rsp - 8) (base + 152)

structure Grant (g : Grants) (base : Val) (s : Cpu) : Prop where
  ip : s.rip = base + 132
  live : s.ms = none
  forward : s.flags.df = false
  canonicalTarget : canonical (target base) = true
  offState : ∀ i < 2096, 8 ≤ (root s + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat
  offSource : ∀ i < 1544, 8 ≤ (buffer s + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat
  loaded : ImageLoaded (target base) (pushed base s)
  text : (textRegion base).Valid
  src : (origin s).Valid
  dst : (dest s).Valid
  slot : (slotRegion s).Valid
  buffers : (origin s).Disjoint (dest s)
  dataOnly : (textRegion base).Disjoint (dest s)
  offStack : (slotRegion s).Disjoint (dest s)
  aligned : (s.regs.rsp - 8).toNat % 16 = 8
  canonicalBack : canonical (base + 152) = true
  back : ¬(textRegion base).Contains (base + 152)
  resume : g.executable (base + 152)
  codeGrant : ∀ a, (textRegion base).Contains a → g.executable a
  sourceGrant : ∀ a, (origin s).Contains a → g.readable a
  stackGrant : ∀ a, (slotRegion s).Contains a → g.readable a
  destinationGrant : ∀ a, (dest s).Contains a → g.writable a

structure Ready (base : Val) (s q : Cpu) : Prop where
  pc : q.rip = target base
  stack : q.regs.rsp = s.regs.rsp - 8
  dst : q.regs.rdi = root s + 496
  src : q.regs.rsi = buffer s
  length : q.regs.rdx = 1544
  back : continuation q = base + 152
  memory : q.mem = pushed base s
  live : q.ms = none
  forward : q.flags.df = false

variable {base : Val} {s q t : Cpu} {g : Grants}

theorem ready (a : Grant g base s) : Ready base s (toRestore s) := by
  obtain ⟨ip,back,dst,src,len,sp,live,mem⟩ := enter_restore a.ip a.live a.canonicalTarget
  refine ⟨ip,sp,dst,src,len,back,mem,live,?_⟩
  obtain ⟨siteIP,active,_⟩ := restore_args s a.live
  have atSite : (execute restoreArgs s).rip = base + BitVec.ofNat 64 (site .restore) := by
    rw [siteIP,a.ip,BitVec.add_assoc];rfl
  rw [toRestore,call_effect .restore base _ active atSite a.canonicalTarget]
  change (execute restoreArgs s).flags.df = false
  simp only [execute,restoreArgs,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ a.live rfl,move_effect _ .rsi .r12 (by exact a.live),
    step_mov_reg_imm .d .rdx 1544 (by exact a.live)]
  exact a.forward

theorem Ready.entry (h : Ready base s q) (a : Grant g base s) : Entry g q := by
  have codeEq : code q = textRegion base := by rw [code,h.pc]; rfl
  have src : source q = origin s := by rw [source,h.src,h.length]; rfl
  have dst : destination q = dest s := by rw [destination,h.dst,h.length]; rfl
  have slot : Copy.X86_64.stack q = slotRegion s := by rw [Copy.X86_64.stack,h.stack]; rfl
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

def Restored (base : Val) (s t : Cpu) (tr : List Observation) : Prop :=
  Copied (toRestore s) t tr ∧ t.rip = base + 152 ∧ t.regs.rsp = s.regs.rsp ∧
    kept t = kept (toRestore s) ∧
    Restore (window s.mem.read (root s)) (window s.mem.read (buffer s)) (window t.mem.read (root s))

theorem restored {tr : List Observation} (a : Grant g base s) (run : Copied (toRestore s) t tr) :
    Restored base s t tr := by
  have h := ready a
  obtain ⟨regs,sp,pc⟩ := _root_.X86_64.discv5_copy.equal.abi _ _ _ _ (h.entry a) run.1
  refine ⟨run,pc.trans h.back,?_,regs,?_⟩
  · rw [sp,h.stack]
    bv_omega
  · have transfer := run.2.2
    rw [h.dst,h.src,h.memory] at transfer
    have restore := transfer.restore (direct_unique (root s))
    intro i hi
    rw [restore i hi]
    split
    · exact store64_outside s.mem _ (base+152) _ (a.offSource _ (by omega))
    · exact store64_outside s.mem _ (base+152) _ (a.offState i hi)

theorem restore_pair {u : Cpu} {k : Grants} (left : Grant g base s) (right : Grant k base u)
    (stack : s.regs.rsp = u.regs.rsp) (scratch : buffer s = buffer u) (state : root s = root u) :
    ∃ t v tr, Restored base s t tr ∧ Restored base u v tr := by
  have a := ready left
  have b := ready right
  have eq : PublicEq (toRestore s) (toRestore u) := by
    constructor <;> simp only [a.pc,b.pc,a.dst,b.dst,a.src,b.src,a.length,b.length,
      a.stack,b.stack,a.back,b.back,stack,scratch,state]
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) (b.entry right) eq
    (by rw [a.length];rfl) (by rw [b.length];rfl)
  exact ⟨t,v,tr,restored left one,restored right two⟩

theorem Restored.finish {x : Input} {req : Request} {sk : Vector UInt8 32}
    {before saved : StateBytes} {key : Fn} {used : Nat} {tr : List Observation}
    (done : Restored base s t tr)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (keptCopy : ∀ i < 1544, window s.mem.read (buffer s) i = saved i)
    (bad : Rejection x req sk before saved (window s.mem.read (root s))) :
    Outcome x req sk key before (window t.mem.read (root s)) used none :=
  (bad.move (fun _ _ => rfl) keptCopy).finish ordered val done.2.2.2.2

end Discv5.RecordChange.X86_64.Recovery
