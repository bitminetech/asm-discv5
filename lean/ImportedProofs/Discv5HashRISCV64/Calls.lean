import ImportedProofs.Discv5HashRISCV64.Image
import Proofs.Discv5BucketRISCV64Execute

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.RISCV64.LinuxRAM

def wrappedAddress : LinkedImage → BitVec 64
  | .runner => 0x45570
  | .node => 0x41330

def copyAddress : LinkedImage → BitVec 64
  | .runner => 0x45380
  | .node => 0x41140

def shaAddress : LinkedImage → BitVec 64
  | .runner => 0x49750
  | .node => 0x459b0

def keccakAddress : LinkedImage → BitVec 64
  | .runner => 0x49c90
  | .node => 0x45ef0

inductive Target
  | copy
  | sha
  | keccak

def edge (linked : LinkedImage) (kind : Target) : Site :=
  match kind with
  | .copy => copyEdge
  | .sha => shaEdge linked
  | .keccak => keccakEdge linked

def delta (linked : LinkedImage) : Target → BitVec 21
  | .copy => -546
  | .sha => if linked = .runner then 16802 else 17986
  | .keccak => if linked = .runner then 18140 else 19324

def destination (linked : LinkedImage) : Target → BitVec 64
  | .copy => copyAddress linked
  | .sha => shaAddress linked
  | .keccak => keccakAddress linked

def callPC (linked : LinkedImage) (kind : Target) : BitVec 64 :=
  wrappedAddress linked + BitVec.ofNat 64 (edge linked kind).offset

def resumePC (linked : LinkedImage) (kind : Target) : BitVec 64 := callPC linked kind + 4#64

theorem member (linked : LinkedImage) (kind : Target) : edge linked kind ∈ sites linked := by
  cases kind <;> simp [edge, sites]

theorem serialized_link (linked : LinkedImage) (kind : Target) :
    (edge linked kind).scalar = .JAL (delta linked kind, .Regidx 1) ∧
    (edge linked kind).encoding.width = 4 ∧
    callPC linked kind + (delta linked kind).signExtend 64 = destination linked kind ∧
    Sail.BitVec.access (destination linked kind) 0 = 0#1 := by
  cases linked <;> cases kind <;> exact ⟨rfl,rfl,rfl,rfl⟩

def seedPC (linked : LinkedImage) (kind : Target) (s : Machine) : Machine :=
  put s .nextPC (resumePC linked kind)

def callee (linked : LinkedImage) (kind : Target) (s : Machine) : Machine :=
  put (put (put (seedPC linked kind s) .nextPC (destination linked kind)) .x1 (resumePC linked kind))
    .PC (destination linked kind)

theorem retire_call (linked : LinkedImage) (kind : Target) (s : Machine)
    (atCall : s.regs.get? .PC = some (callPC linked kind))
    (profile : (currentlyEnabled .Ext_Zca).run (seedPC linked kind s) =
        .ok true (seedPC linked kind s)) :
    (retireDecoded (edge linked kind).encoding.width (edge linked kind).instr).run s =
      .ok true (callee linked kind s) := by
  obtain ⟨opcode, width, target, aligned⟩ := serialized_link linked kind
  let ready := seedPC linked kind s
  have readyPC : ready.regs.get? .PC = some (callPC linked kind) :=
    (read_put_other _ _ _ _ (by decide)).trans atCall
  have next : ready.regs.get? .nextPC = some (resumePC linked kind) := read_put _ _ _
  have actual := Discv5.Bucket.RISCV64.jump_link (s := ready) (delta linked kind) _ _
    readyPC next (target.symm ▸ aligned) profile
  rw [target] at actual
  have pc : (get_arch_pc ()).run s = .ok (callPC linked kind) s := run_read s .PC _ atCall
  have saved : (put (put ready .nextPC (destination linked kind)) .x1
      (resumePC linked kind)).regs.get? .nextPC = some (destination linked kind) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  simp only [retireDecoded, run_bind, pc, width, run_next_pc, scalar_of_site (member linked kind), opcode]
  have executed : (Discv5.Bucket.RISCV64.executeScalar (.JAL (delta linked kind, .Regidx 1))).run
      (put s .nextPC (callPC linked kind + 4#64)) =
      .ok (.Retire_Success ()) (put (put ready .nextPC (destination linked kind)) .x1 (resumePC linked kind)) :=
    actual
  rw [executed]
  simp only [run_bind, run_tick _ _ saved, run_pure]
  all_goals rfl

end Discv5.Hash.RISCV64
