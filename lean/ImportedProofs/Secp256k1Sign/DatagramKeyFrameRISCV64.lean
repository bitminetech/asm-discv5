import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Discv5OnHandshake.RISCV64KeyUnique

namespace Discv5.OnHandshake.RISCV64

open Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement)
open Discv5.Hash.RISCV64 (LinkedImage)
open PacketEncode.RISCV64 (ramView)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : Machine} {i : Input}
  {p : Placement} {linked : LinkedImage} {c : Driver p linked l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {q : Address}

open DeriveKeys.RISCV64 (Invocation)

/-- The loader can present a key-derivation invocation whose physical
    RAM grant leaves the byte to the caller. -/
def KeyFree (k : DeriveKeys.RISCV64.LinkLayout) (s : Machine) (addr : Address) :=
  ∃ x : Invocation k, x.world.entered = s ∧ ¬x.world.ordinary addr

theorem key_keep {k : DeriveKeys.RISCV64.LinkLayout} {steps : Nat}
    {x : Invocation k} (entry : x.world.entered = s)
    (path : x.Scheduled (fun _ => none) 0 steps t) (free : KeyFree k s q) :
    t.mem[q.toNat]? = s.mem[q.toNat]? := by
  obtain ⟨y,start,away⟩ := free
  have proof := DeriveKeys.RISCV64.requirements_iff.mp _root_.RISCV64.discv5_derive_keys.equal k
  obtain ⟨_,u,other⟩ := (proof.termination y (fun _ => none) 0).1
  have ram := (proof.memorySafety _ _ _ _ _ other).1
  have lr : x.cpu.reg 1 = y.cpu.reg 1 := by
    have left := x.world.entry.regs.gprs 1
    have right := y.world.entry.regs.gprs 1
    rw [entry] at left
    rw [start] at right
    exact Option.some.inj (left.symm.trans right)
  have left := path.1
  have right := other.1
  rw [entry] at left
  rw [start] at right ram
  rw [physical_return lr left right path.2 other.2]
  exact ram.outside q away

end Discv5.OnHandshake.RISCV64
