import ImportedProofs.Secp256k1Sign.StepShortRAMX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

namespace Example


open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

def insideGrant (a : DataAccess) (j : Nat) :=
  let q := a.address + BitVec.ofNat 64 j
  canonical q && decide (q.toNat < (if a.write then 1048576 else 4194304))

def checked : List Instr → Cpu → Bool
  | [], _ => true
  | i :: tail, s =>
    match localAccesses s i with
    | none => false
    | some xs => xs.all (fun a => (List.range a.bytes).all (insideGrant a)) && checked tail (step i s)

theorem grants {ops} (h : checked ops s) : DataGrants auth ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i ops ih =>
    rw [checked] at h
    split at h
    · contradiction
    next xs eq =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨ok,rest⟩ := h
      refine ⟨⟨xs,eq,?_⟩,ih rest⟩
      rintro a ha _ ⟨j,hj,rfl⟩
      have yes := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) j (List.mem_range.mpr hj)
      simp only [insideGrant,Bool.and_eq_true,decide_eq_true_eq] at yes
      refine ⟨yes.1,?_⟩
      have data := yes.2
      split at data <;> rename_i k <;> simpa [k,auth] using data

theorem entry (secret : Bool) : Begin .linuxNode auth 2097152 (cpu secret) := by
  refine ⟨rfl,rfl,(loaded secret),?_,grants (by cases secret <;> decide +kernel),grants (by cases secret <;> decide +kernel),by decide⟩
  exact fun q h => Nat.not_lt.mpr h.1

theorem exit (secret : Bool) : ExitAccess auth (cpu secret) (testedScratch (cpu secret)) :=
  ⟨by cases secret <;> decide +kernel,grants (by cases secret <;> decide +kernel)⟩

theorem size (secret : Bool) : scratchBytes (cpu secret) = (input secret).scratch := by cases secret <;> decide +kernel

end Example

end Discv5.Step.X86_64
