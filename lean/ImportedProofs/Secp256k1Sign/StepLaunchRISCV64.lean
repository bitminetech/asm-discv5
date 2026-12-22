import ImportedProofs.Secp256k1Sign.StepInvokeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

variable {c : Command}

open LeanRV64D
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem launch (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l base s)
    {layout ordinary entered initial m}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (sys : SystemRegistersAgree entered m)
    (perms : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (aligned : Sail.BitVec.access (base + relative l (commandEdge c)) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite l (commandEdge c)).instr] out ∧
      VirtualState layout out (invoke l base c s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches l (commandEdge c) base, a.Within layout.observed) := by
  have ip : s.pc = base + BitVec.ofNat 64 (callSite l (commandEdge c)).offset := by
    rw [location];exact pc
  obtain ⟨even,exec,bits⟩ := code.call (commandEdge c) ip
  exact scheduled l (commandEdge c) base platform ip bits view sys perms ram exec even aligned peer

end Discv5.Step.RISCV64
