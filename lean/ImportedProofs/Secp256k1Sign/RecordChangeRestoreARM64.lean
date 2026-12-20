import ImportedProofs.Secp256k1Sign.RecordChangeUndoARM64
import ImportedProofs.Secp256k1Sign.RecordChangeOpenARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRollbackARM64
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.RecordChange.ARM64.Recovery

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded


def target (base : Address) := base - BitVec.ofNat 64 (distance .restore)
def root (s : State) := s.readReg64 .x20
def buffer (s : State) := s.readReg64 .x21

structure Grant (base : Address) (s : State) : Prop where
  live : s.status = .Running
  ip : s.pc = base + 168
  loaded : ImageLoaded (target base) s.mem
  outside : ¬Within (target base) 48 (base + 184)
  writable : s.mem.canWrite (root s + 496) 1544 = true
  readable : s.mem.canRead (buffer s) 1544 = true
  dataOnly : ∀ a, Within (target base) 48 a → ¬Within (root s + 496) 1544 a
  apart : ∀ a, Within (buffer s) 1544 a → ¬Within (root s + 496) 1544 a
  text : Region.Valid ⟨target base,48⟩
  src : Region.Valid ⟨buffer s,1544⟩
  dst : Region.Valid ⟨root s + 496,1544⟩
  aligned : s.sp.toNat % 16 = 0
  back : (base + 184).toNat % 4 = 0
  resume : s.mem.canExec (base + 184) 4 = true

structure Ready (base : Address) (s q : State) : Prop where
  pc : q.pc = target base
  stack : q.sp = s.sp
  dst : destination q = root s + 496
  src : source q = buffer s
  length : size q = 1544
  back : continuation q = base + 184
  memory : q.mem = s.mem
  live : q.status = .Running

variable {base : Address} {s q t : State}

theorem ready (g : Grant base s) : Ready base s (toRestore s) := by
  obtain ⟨ip,back,dst,src,len,sp,live,mem⟩ := enter_restore g.ip
  exact ⟨ip,sp,dst,src,by change ((toRestore s).readReg64 .x2).toNat = _; rw [len];rfl,
    back,mem,live.trans g.live⟩

theorem Ready.entry (atCall : Ready base s q) (g : Grant base s) : Entry q := by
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
  · rw [atCall.length,src,dst]; exact g.apart
  · rw [atCall.pc]; exact g.text
  · rw [atCall.length,atCall.src]; exact g.src
  · rw [atCall.length,atCall.dst]; exact g.dst
  · rw [atCall.stack]; exact g.aligned
  · rw [atCall.back]; exact g.back
  · rw [atCall.memory,atCall.back]; exact g.resume

def Restored (base : Address) (s t : State) (tr : List Observation) : Prop :=
  Copied (toRestore s) t tr ∧ t.pc = base + 184 ∧ kept t = kept (toRestore s) ∧
    Restore (window s.mem.read8 (root s)) (window s.mem.read8 (buffer s)) (window t.mem.read8 (root s))

theorem restored {tr : List Observation} (g : Grant base s) (run : Copied (toRestore s) t tr) :
    Restored base s t tr := by
  have h := ready g
  obtain ⟨pc,regs⟩ := _root_.ARM64.discv5_copy.equal.abi _ _ _ (h.entry g) run.1
  have transfer := run.2.2
  rw [h.dst,h.src,h.memory] at transfer
  exact ⟨run,pc.trans h.back,regs,transfer.restore (direct_unique (root s))⟩

theorem restore_pair {u : State} (left : Grant base s) (right : Grant base u)
    (stack : s.sp = u.sp) (scratch : buffer s = buffer u) (state : root s = root u) :
    ∃ t v tr, Restored base s t tr ∧ Restored base u v tr := by
  have a := ready left
  have b := ready right
  have eq : PublicEq (toRestore s) (toRestore u) := by
    constructor <;> simp only [a.pc,b.pc,a.dst,b.dst,a.src,b.src,a.length,b.length,
      a.stack,b.stack,a.back,b.back,stack,scratch,state]
  obtain ⟨t,v,tr,one,two⟩ := copy_pair (a.entry left) (b.entry right) eq a.length b.length
  exact ⟨t,v,tr,restored left one,restored right two⟩

theorem Restored.finish {x : Input} {req : Request} {sk : Vector UInt8 32}
    {before saved : StateBytes} {key : Fn} {used : Nat} {tr : List Observation}
    (done : Restored base s t tr)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (keptCopy : ∀ i < 1544, window s.mem.read8 (buffer s) i = saved i)
    (bad : Rejection x req sk before saved (window s.mem.read8 (root s))) :
    Outcome x req sk key before (window t.mem.read8 (root s)) used none :=
  (bad.move (fun _ _ => rfl) keptCopy).finish ordered val done.2.2.2

end Discv5.RecordChange.ARM64.Recovery
