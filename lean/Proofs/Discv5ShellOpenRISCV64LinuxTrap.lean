import Proofs.Discv5ShellOpenRISCV64LinuxScratch

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

open Discv5.ShellReceive.RISCV64.Linux (Outside trapPrepare completeRegisters)
open Discv5.ShellNow.LinuxRISCV64 (userEnvCall)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

abbrev record (s : Machine) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :=
  receipt generic (scratch s) ep (allocated c.replies) c op

theorem Cursor.trap (p : Cursor ep c place s rf state slot v log bound)
    (e : Entry place ep s) (op : Operation) (dest : Slot)
    (offset : (siteAt slot).offset = trapOffset op)
    (ins : (siteAt slot).instr = .ECALL ())
    (edge : sitePC (pc s) slot + 4 = sitePC (pc s) dest)
    (args : arguments place state.machine op = request generic (scratch s) ep (allocated c.replies) op)
    (grant : trapLoan place s state.machine op := by trivial) :
    ∃ after, Cursor ep c place s rf after dest v (log ++ [record s ep c op]) (bound + 1) ∧
      after.registers = update state.registers .a0 (returned c.replies op) ∧
      after.machine.mem = (called place state.machine c op).mem := by
  let t := state.machine
  let current := pc t
  let next := current + 4
  let event := Observation.trap current (granulesAt current (siteAt slot).encoding) (arguments place t op)
  let result : RunState :=
    ⟨called place t c op, update state.registers .a0 (returned c.replies op),
      state.trace ++ [event], state.effects ++ [observed place t c op]⟩
  have curr : current = sitePC (pc s) slot := by simp [current, t, pc, p.reached.address]
  have stable := p.reached.frame.runtime e
  have start := currentAt_of_entry e ⟨stable, p.reached.frame.memory⟩ (slotListed slot) p.reached.address
  have prep := trapPrepare (stable.1.trans e.user) p.reached.address
  have run := Replay.trap (c := c) (siteAt slot) start op offset ins grant prep (.done _)
  have limited := writesLimited place s t c op args
  have done : Reached ep c place s result (sitePC (pc s) dest) := by
    refine ⟨?_, completeRegisters p.reached.regs next _ _,
      p.reached.frame.trans (completeKept limited (fun _ h => h.writable e) next _),
      p.reached.replay.append run, ?_, ?_⟩
    · have atPC : result.machine.regs.get? .PC = some next := read_put _ _ _
      rw [atPC, show next = sitePC (pc s) dest from (congrArg (· + 4) curr).trans edge]
    · intro a b peer
      exact (p.reached.peers a b peer).append (patchTrap e p.reached.frame p.reached.address
        offset ins grant c peer)
    · have live : sitePC (layout ep s).base slot ≠ (layout ep s).stop :=
        curr ▸ (show current ≠ link s from start.2.2.1)
      have step := Guide.trap (p := layout ep s) (q := c.replies) slot (observed place t c op)
        ins live (.done _)
      have path := p.reached.guide.append step
      change Guide (layout ep s) c.replies (pc s) (state.trace ++ [event])
        (state.effects ++ [observed place t c op]) _
      unfold event
      rw [curr, ← edge]
      exact path
  refine ⟨result, ⟨done, p.stack, p.source, p.ctx, p.event, saved_unchanged e p.saved limited,
    tail_unchanged e p.tail limited, output_unchanged e p.output limited, ?_, ?_⟩, rfl, rfl⟩
  · change state.effects ++ [observed place state.machine c op] = _
    unfold observed record receipt
    rw [args, p.receipts]
  · change (state.trace ++ [event]).length ≤ _
    rw [List.length_append, List.length_singleton]
    exact Nat.add_le_add_right p.budget _

end Discv5.ShellOpen.RISCV64.Linux
