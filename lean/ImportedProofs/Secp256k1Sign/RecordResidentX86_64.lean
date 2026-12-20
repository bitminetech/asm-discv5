import ImportedProofs.Secp256k1Sign.RecordToSignerX86_64
import ImportedProofs.Secp256k1Sign.RecordTailRunX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

def headerAuth (a : Authority) : RLPHeader.X86_64.Authority := ⟨a.readable,a.writable,a.executable⟩
def bytesAuth (a : Authority) : RLPBytes.X86_64.Authority := ⟨a.readable,a.writable,a.executable⟩
def copyAuth (a : Authority) : Copy.X86_64.Grants := ⟨a.executable,a.readable,a.writable⟩

def childPC (l : LinkLayout) (base : Val) (e : Edge) := base + BitVec.ofInt 64 (targetOffset l e)
def backPC (base : Val) (e : Edge) := base + BitVec.ofNat 64 (site e + 5)

def Resident (pc : Val) (bs : List UInt8) (m : Mem) : Prop :=
  (List.range bs.length).map (fun i => UInt8.ofBitVec (m.read (pc + BitVec.ofNat 64 i))) = bs

structure ResidentCall (a : Authority) (l : LinkLayout) (base work : Val) (e : Edge)
    (bs : List UInt8) (size : Nat) (dst : Region) (m : Mem) : Prop where
  loaded : Resident (childPC l base e) bs m
  length : bs.length = size
  valid : Region.Valid ⟨childPC l base e,size⟩
  apart : ∀ q, (⟨childPC l base e,size⟩ : Region).Contains q → ¬storage work 1992 56 q
  separate : (⟨childPC l base e,size⟩ : Region).Disjoint dst
  canonicalCode : ∀ j < size, canonical (childPC l base e + BitVec.ofNat 64 j) = true
  fetch : ∀ q, (⟨childPC l base e,size⟩ : Region).Contains q → a.executable q
  back : canonical (backPC base e) = true
  outside : ¬ (⟨childPC l base e,size⟩ : Region).Contains (backPC base e)
  resume : a.executable (backPC base e)

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

theorem ResidentCall.transport (h : ResidentCall a l base work edge bs size dst m)
    (same : ∀ q, (⟨childPC l base edge,size⟩ : Region).Contains q → n.read q = m.read q) :
    ResidentCall a l base work edge bs size dst n := by
  refine {h with loaded := Eq.trans ?_ h.loaded}
  apply List.map_congr_left
  intro j hit
  have limit := List.mem_range.mp hit
  rw [h.length] at limit
  exact congrArg UInt8.ofBitVec (same _ (offset_in h.valid limit))

theorem ResidentCall.updated (h : ResidentCall a l base work edge bs size dst m)
    (steps : RecordBuild.Stable work 1992 56 (byteView m) (byteView n)) :
    ResidentCall a l base work edge bs size dst n := by
  apply h.transport
  intro q hit
  have eq := Crypto.ARM64.Imported.read8_of_cell _ (steps.outside q (h.apart q hit))
  simpa only [Crypto.X86_64.byteView_read] using eq

theorem ResidentCall.entered (h : ResidentCall a l base work edge bs size dst s.mem)
    (room : SignSpace state work 1992) (sp : s.regs.rsp = work) :
    ResidentCall a l base work edge bs size dst (enter edge l base s).mem := by
  apply h.updated
  change RecordBuild.Stable _ _ _ _ (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) (backPC base edge)))
  rw [sp]
  exact widen_local (return_write _ _ _) room (by intro;decide)

structure StackAccess (a : Authority) (state work : Val) : Prop where
  valid : (stackCell work).Valid
  data : (stackCell work).Disjoint ⟨state,2096⟩
  buffer : (stackCell work).Disjoint ⟨work,2112⟩
  aligned : (work - 8#64).toNat % 16 = 8
  address : canonical work = true
  read : ∀ q, (stackCell work).Contains q → a.readable q
  write : ∀ q, (stackCell work).Contains q → a.writable q

theorem SignGrant.slot (g : SignGrant a state work addr i)
    (room : SignSpace state work 1992) (canon : canonical work = true) : StackAccess a state work := by
  have low := room.available
  have sub (q : Val) (hit : (stackCell work).Contains q) : (stackRegion work 1992).Contains q :=
    room.slice_below (offset := 0) (len := 8) (by decide) q hit
  refine ⟨stackRegion_valid work 8 (by omega),fun q hit key => room.distinct q ⟨sub q hit,key⟩,
    fun q hit buf => room.lower_workspace q ⟨sub q hit,buf⟩,?_,canon,
    fun q hit => (g.lowerRead.grant _ (sub q hit)).2,fun q hit => (g.lowerWrite.grant _ (sub q hit)).2⟩
  have align := room.aligned
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ work.toNat;omega)]
  change (work.toNat - 8) % 16 = 8
  omega

end Discv5.RecordBuild.X86_64
