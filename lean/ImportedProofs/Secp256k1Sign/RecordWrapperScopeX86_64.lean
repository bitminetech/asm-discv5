import ImportedProofs.Secp256k1Sign.RecordCryptoEventsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}
open Crypto.ARM64.Imported (DataAccess)

def Covered (base : Address) (n : Nat) (start : Address) (width : Nat) :=
  (start - base).toNat + width ≤ n

theorem Covered.byte {n width : Nat} {start : Address} (h : Covered base n start width)
    (i : Nat) (small : i < width) :
    ∃ j < n, start + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j := by
  refine ⟨(start - base).toNat + i,by unfold Covered at h;omega,?_⟩
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc]
  bv_omega

structure LocalLoans (base state work : Address) (scope : BorrowScope) : Prop where
  text : ∀ j < extent, scope.protected (base + BitVec.ofNat 64 j)
  data : ∀ j < 2096, scope.exclusive (state + BitVec.ofNat 64 j)
  stack : ∀ j < 2168, scope.exclusive (work + BitVec.ofNat 64 j)
  childSlot : ∀ j < 8, scope.exclusive (work - 8 + BitVec.ofNat 64 j)
  callerSlot : ∀ j < 8, scope.protected (work + 2168 + BitVec.ofNat 64 j)

def DataCovered (state work : Address) (d : DataAccess) :=
  Covered state 2096 d.address d.bytes ∨ Covered work 2168 d.address d.bytes ∨
  Covered (work - 8) 8 d.address d.bytes ∨ (d.write = false ∧ Covered (work + 2168) 8 d.address d.bytes)

def BlockCovered (base state work : Address) (trace : List Event) :=
  ∀ e ∈ trace, Covered base extent e.1 e.2.1.len ∧ ∀ d ∈ e.2.2, DataCovered state work d

theorem LocalLoans.data_byte {d : DataAccess} (h : LocalLoans base state work scope)
    (ok : DataCovered state work d) (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with arg | frame | child | ⟨read,caller⟩
  · obtain ⟨i,fit,eq⟩ := arg.byte j small
    rw [eq];exact ⟨.inr (h.data i fit),fun _ => h.data i fit⟩
  · obtain ⟨i,fit,eq⟩ := frame.byte j small
    rw [eq];exact ⟨.inr (h.stack i fit),fun _ => h.stack i fit⟩
  · obtain ⟨i,fit,eq⟩ := child.byte j small
    rw [eq];exact ⟨.inr (h.childSlot i fit),fun _ => h.childSlot i fit⟩
  · obtain ⟨i,fit,eq⟩ := caller.byte j small
    rw [eq];exact ⟨h.callerSlot i fit,fun write => by simp [read] at write⟩

theorem BlockCovered.allowed {trace} (h : BlockCovered base state work trace)
    (loan : LocalLoans base state work scope) : Allowed scope (trace.map reported) := by
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨pc,data⟩ := h e hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,fit,rfl⟩ | ⟨d,mem,_,j,fit,rfl⟩)
    · obtain ⟨k,small,eq⟩ := pc.byte j fit
      exact eq.symm ▸ loan.text k small
    · exact (loan.data_byte (data d mem) j fit).1
  · rintro _ ⟨d,mem,write,j,fit,rfl⟩
    exact (loan.data_byte (data d mem) j fit).2 write

theorem BlockCovered.append {xs ys} (left : BlockCovered base state work xs)
    (right : BlockCovered base state work ys) : BlockCovered base state work (xs ++ ys) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (left e) (right e)

theorem metadata_covered {i e} (it : Iteration x i e) (part : Part) :
    Covered state 2096 (part.sizeAddress (location state i)) 1 := by
  have le := it.next
  have off : part.metadata ≤ 1 := by cases part <;> decide
  rw [Part.sizeAddress,location,BitVec.add_assoc,← BitVec.ofNat_add]
  unfold Covered
  rw [BitVec.add_comm state,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem covered_add (base d : Address) (n w : Nat) :
    Covered base n (base + d) w ↔ d.toNat + w ≤ n := by
  rw [Covered,BitVec.add_comm base,BitVec.add_sub_cancel]

theorem covered_self (base : Address) (n w : Nat) :
    Covered base n base w ↔ w ≤ n := by simp [Covered]

end Discv5.RecordBuild.X86_64
