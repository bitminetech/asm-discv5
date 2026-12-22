import ImportedProofs.Secp256k1Sign.StepInvokeX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

variable {c : Command}

variable {exec : Word → Prop}

theorem launch (pc : s.rip = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l exec base s) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l (commandEdge c))) = true) :
    Fetched exec s (branch l (commandEdge c)) ∧
      step (branch l (commandEdge c)) s = invoke l base c s :=
  ⟨code.instruction (n := site (commandEdge c)) pc (call_decoded l (commandEdge c)).1,
   call_effect l (commandEdge c) base s live pc target⟩

end Discv5.Step.X86_64
