import ImportedProofs.Discv5OnMessagePacket.RISCV64Lookup
import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5OnMessagePacket.Align

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)

structure AtChild (base : Address) (l : Layout) (slot : Address) (port : Port) (t : Machine) : Prop where
  args : InPlace l.scratch.base slot t port
  pc : t.regs.get? .PC = some (childPC base (targetChild port))
  link : t.regs.get? .x1 = some (sitePC base (resumeSite port))
  sp : t.regs.get? .x2 = some (callSP l)
  aligned : (callSP l).toNat % 16 = 0

def callTrace (base : Address) (port : Port) :=
  prepareTrace base port ++ branchTrace base port

def callState (base : Address) (l : Layout) (slot : Address) (s : Machine) (port : Port) :=
  launch base port (prepare base l.scratch.base slot s port)

theorem call_packet {p : Placement} {base stop : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .riscv64)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) {slot : Address} {port : Port}
    (pc : s.regs.get? .PC = some (sitePC base (entrySite port)))
    (sp : s.regs.get? .x2 = some (resumeSP l))
    (args : Before l.scratch.base slot s port)
    (target : Sail.BitVec.access (childPC base (targetChild port)) 0 = 0#1)
    :
    let t := callState base l slot s port
    BodyReplay base stop s (callTrace base port) t ∧
    AtChild base l slot port t ∧
    Intact l (ramView p s) (ramView p t) ∧
    SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l) ∧ Kept s t ∧ t.mem = s.mem := by
  obtain ⟨path,placed,head,ret,mem,kept⟩ := invoke region port pc args target
  have aligned := child_alignment v
  simp only [Layout.linkBytes,PacketEncode.Frame.linkSize,arch] at aligned
  have eq := (resume_call (l := l) (by rw [arch]; decide)).1
  have ptr : (callState base l slot s port).regs.get? .x2 = s.regs.get? .x2 := by
    cases port <;> simp (disch := decide) only [callState,launch,prepare,called,
      sessionArgsState,decryptArgsState,dispatchArgsState,probeArgsState,allocateArgsState,
      createArgsState,sendArgsState,advance_other,read_put_other]
  refine ⟨path,⟨placed,head,ret,ptr.trans (sp.trans (congrArg some eq)),aligned⟩,?_,?_,kept,mem⟩
  · intro q _
    exact congrArg (fun z => Option.getD (z[(p.physical q).toNat]?) 0) mem
  · refine ⟨(saves_inside v).1,fun q _ => ?_⟩
    exact congrArg (fun z => Option.getD (z[(p.physical q).toNat]?) 0) mem

end Discv5.OnMessagePacket.RISCV64
