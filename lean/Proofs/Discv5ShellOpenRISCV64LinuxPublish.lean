import Proofs.Discv5ShellOpenRISCV64LinuxEndpoint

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

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}


theorem publish (e : Entry place ep s) (known : agrees s rf)
    (bytes : NameBytes place s c) (ready : ReadyEndpoint ep c place s rf) : Done ep c place s rf := by
  obtain ⟨ok, ⟨addr, reply⟩, _, p75, fd, mem⟩ := ready
  obtain ⟨_, start, keep⟩ := enterEndpoint e p75 mem
  obtain ⟨_, p78, same⟩ := runEndpoint e start bytes reply
  obtain ⟨_, p79, _⟩ := p78.store e 79 .fd .s4 .s2 0 (allocated c.replies).fd
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 224#64 + 4#64 = pc s + 228#64; rw [BitVec.add_assoc]; rfl)
    (same.trans (keep.trans fd)) p78.ctx rfl
  obtain ⟨_, p87, _, _⟩ := p79.advance e 87
    (by change pc s + 228#64 + 26#64 = pc s + 254#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨out, receipts⟩ := nameProjection ok
  unfold Done
  rw [out, receipts]
  simp only [inspectName, reply, issue, List.append_nil]
  have eq : putCell (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2) .fd
      (allocated c.replies).fd = resultView ep
      ⟨⟨(allocated c.replies).fd, .released⟩, 0, (Discv5.ShellEndpoint.reference addr).2, 0, 56, 6⟩ := by
    funext i
    cases i <;> rfl
  rw [eq] at p87
  exact finish e known p87 (by decide)

theorem execute (e : Entry place ep s) (known : agrees s rf) (env : Available ep owner resources c)
    (bytes : NameBytes place s c) : Done ep c place s rf := by
  rcases configure e known env with done | configured
  · exact done
  rcases boundOrFailed e known env configured with done | bound
  · exact done
  rcases nameResult e known env bound with done | ready
  · exact done
  exact publish e known bytes ready


end Discv5.ShellOpen.RISCV64.Linux
