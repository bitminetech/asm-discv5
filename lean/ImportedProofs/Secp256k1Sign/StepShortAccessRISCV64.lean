import ImportedProofs.Secp256k1Sign.StepShortRAMRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

namespace Example


def checked : List Operation → CPU → Bool
  | [], _ => true
  | i :: tail, s =>
    let xs := (i.accesses s).tail
    decide (i.accesses s = Access.fetch s.pc i.width :: xs) &&
      xs.all (fun a => a.permitted s.mem) && checked tail (i.step s)

theorem grants {ops} (h : checked ops s) : Ready ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op ops ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨.inr ⟨_,h.1.1,List.all_eq_true.mp h.1.2⟩,ih h.2⟩

theorem entry (secret : Bool) : Begin .linuxNode 2097152 (cpu secret) :=
  ⟨rfl,(installed secret),grants (by cases secret <;> decide +kernel),grants (by cases secret <;> decide +kernel)⟩

theorem exit (secret : Bool) : ExitAccess (cpu secret) (testedScratch (cpu secret)) :=
  ⟨by cases secret <;> decide +kernel,grants (by cases secret <;> decide +kernel)⟩

theorem size (secret : Bool) : scratchBytes (cpu secret) = (input secret).scratch := by cases secret <;> decide +kernel

end Example

end Discv5.Step.RISCV64
