import ImportedProofs.Discv5SendWhoareyouARM64.Prepare

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.ARM64.Imported (loaded_fetch_of_fetch instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)

inductive Callee
  | copyHeader | maskHeader | copyIV | copyMasked | enqueue
  deriving DecidableEq

def Callee.site : Callee → Fin 57
  | .copyHeader => 26
  | .maskHeader => 31
  | .copyIV => 43
  | .copyMasked => 46
  | .enqueue => 49

def Callee.target (copy ctr sendPacket : Address) : Callee → Address
  | .copyHeader | .copyIV | .copyMasked => copy
  | .maskHeader => ctr
  | .enqueue => sendPacket

def Callee.displacement (callee : Callee) (base copy ctr sendPacket : Address) : Address :=
  callee.target copy ctr sendPacket - (base + BitVec.ofNat 64 (4 * callee.site.val))

theorem Callee.linked {base copy ctr sendPacket : Address} {calls : CallWords}
    (relocations : Relocations base copy ctr sendPacket calls) (callee : Callee) :
    decode ((words calls)[callee.site.val]!) = some (.bl (callee.displacement base copy ctr sendPacket)) := by
  cases callee
  · exact relocations.copyHeader
  · exact relocations.maskHeader
  · exact relocations.copyIV
  · exact relocations.copyMasked
  · exact relocations.enqueue

def called (s : State) (target : Address) : State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC target

theorem call_execution {base copy ctr sendPacket : Address} {calls : CallWords} {s : State}
    (callee : Callee) (relocations : Relocations base copy ctr sendPacket calls)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * callee.site.val))
    (loaded : (program calls base).CodeLoaded s.mem) (live : s.status = .Running) :
    let instruction := Instr.bl (callee.displacement base copy ctr sendPacket)
    Replay (program calls base) s [instruction] [instructionObservation instruction s]
      (called s (callee.target copy ctr sendPacket)) := by
  have declared := fetch_at base calls callee.site
  rw [← pc, callee.linked relocations] at declared
  have target : s.pc + callee.displacement base copy ctr sendPacket =
      callee.target copy ctr sendPacket := by
    unfold Callee.displacement
    rw [← pc, BitVec.add_comm, BitVec.sub_add_cancel]
  have executed : execute (.bl (callee.displacement base copy ctr sendPacket)) s =
      called s (callee.target copy ctr sendPacket) := by
    change (s.writeReg64 .lr (s.pc + 4#64)).setPC
      (s.pc + callee.displacement base copy ctr sendPacket) = _
    rw [target]
    rfl
  refine .step live declared (loaded_fetch_of_fetch loaded declared) ?_
  rw [executed]
  exact .nil _ live

theorem return_execution {base : Address} {calls : CallWords} {s : State}
    (pc : s.pc = base + 224#64) (loaded : (program calls base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay (program calls base) s [.ret .lr] [instructionObservation (.ret .lr) s]
      (s.setPC (s.readReg64 .lr)) := by
  have declared : (program calls base).fetch (base + 224#64) = decode ((words calls)[56]!) :=
    fetch_at base calls ⟨56, by decide⟩
  have decoded : decode ((words calls)[56]!) = some (.ret .lr) := by
    exact (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  rw [← pc, decoded] at declared
  exact .step live declared (loaded_fetch_of_fetch loaded declared) (.nil _ live)

end Discv5.SendWhoareyou.ARM64
