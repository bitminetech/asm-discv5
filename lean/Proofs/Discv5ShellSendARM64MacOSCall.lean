import Proofs.Discv5ShellSendARM64MacOSSlots

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)
open Discv5.Bucket.ARM64 (write64_outside offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

def callSite : Import → Nat
  | .sendto => 29
  | .errno => 31

def atImport (s : State) (name : Import) (u : State) : State :=
  (u.writeReg64 .lr (importResume s.pc name)).setPC (stubPC s.pc name)

theorem callerBL {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (stable : MemoryFrame loader s u) (pc : u.pc = sitePC s.pc (callSite name)) (live : u.status = .Running) :
    Replay env loader s.pc (continuation s) phase u [.ordinary ⟨sitePC s.pc (callSite name), none, none⟩]
      [] phase (atImport s name u) := by
  cases name
  · have step : (program s.pc).evalInst instructions[29]! u = atImport s .sendto u := by
      change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 0x430#64) = _
      rw [pc, show sitePC s.pc (callSite .sendto) + 4#64 = importResume s.pc .sendto from site_advance _ _]
      unfold atImport sitePC callSite stubPC
      rw [BitVec.add_assoc]
      rfl
    have x := retire entry env phase ⟨29, by decide⟩ stable live pc step
    change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at x
    rw [pc] at x
    exact x
  · have step : (program s.pc).evalInst instructions[31]! u = atImport s .errno u := by
      change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 0x434#64) = _
      rw [pc, show sitePC s.pc (callSite .errno) + 4#64 = importResume s.pc .errno from site_advance _ _]
      unfold atImport sitePC callSite stubPC
      rw [BitVec.add_assoc]
      rfl
    have x := retire entry env phase ⟨31, by decide⟩ stable live pc step
    change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at x
    rw [pc] at x
    exact x

theorem importRegs (s u : State) (env : Environment) (loader : Loader) (name : Import)
    (i : BitVec 5) (kept : i.toNat ≤ 8 ∨ 18 ≤ i.toNat) :
    (importState loader env s name u).regs.read i = u.regs.read i := by
  have h16 : i ≠ 16#5 := by
    intro eq
    subst i
    simp at kept
  simp [importState, afterStub, stubPointer, stubPage, State.setPC, State.writeReg64,
    RegFile.read, RegFile.write, h16]

theorem importPC (s u : State) (env : Environment) (loader : Loader) (name : Import) :
    (importState loader env s name u).pc = loader.api name := rfl

theorem importSP (s u : State) (env : Environment) (loader : Loader) (name : Import)
    (sp : u.sp = (frame s).base) :
    (importState loader env s name u).sp = (frame s).base := sp

theorem importLive (s u : State) (env : Environment) (loader : Loader) (name : Import) :
    (importState loader env s name u).status = u.status := rfl

theorem importFrame {loader table socket act s u} (_entry : Entry loader table socket act s)
    (env : Environment) (name : Import) (stable : MemoryFrame loader s u) :
    MemoryFrame loader s (importState loader env s name u) := stable

end Discv5.ShellSend.ARM64.MacOS
