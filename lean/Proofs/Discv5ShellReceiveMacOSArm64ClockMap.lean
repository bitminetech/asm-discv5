import Proofs.Discv5ShellReceiveMacOSArm64ClockEntry

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now
open Discv5.ShellNow.ARM64.System
open Discv5.Bucket.ARM64 (write64_bytes read64_write64_disjoint write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

def start (s : State) := LocalCall.now.target s.pc
def savedBase (s : State) := s.sp - 272#64
def stackBase (s : State) := savedBase s - 64#64
def stub (s : State) := importPC .macos (start s)
def got (s : State) := slot .macos (start s)

/-- The clock, its import and the 64 bytes beneath Receive's 272-byte
frame are mapped before the wrapper starts. -/
structure ClockMap (s : State) (api : Address) (m : Memory) : Prop where
  code : Loaded (words .macos) (start s) m
  helper : Loaded (importWords .macos) (stub s) m
  slotRead : m.canRead (got s) 8 = true
  eager : m.read64 (got s) = api
  executable : m.canExec api 4 = true
  read : m.canRead (stackBase s) 64 = true
  write : m.canWrite (stackBase s) 64 = true

def Fixed (s : State) (a : Address) :=
  ¬ Within (savedBase s) 64 a

structure ClockSeparate (s : State) : Prop where
  code : ∀ a, Within (start s) (4 * (words .macos).length) a → Fixed s a
  stubCode : ∀ a, Within (stub s) (4 * (importWords .macos).length) a → Fixed s a
  pointer : ∀ a, Within (got s) 8 a → Fixed s a

theorem ClockMap.store {s : State} {api : Address} {m : Memory}
    (map : ClockMap s api m) (sep : ClockSeparate s) (off : Nat) (fits : off + 8 ≤ 64)
    (value : Address) :
    ClockMap s api (m.write64 (savedBase s + BitVec.ofNat 64 off) value) := by
  have apart (a : Address) (h : Fixed s a) : ¬ Within (savedBase s + BitVec.ofNat 64 off) 8 a := by
    rintro ⟨i,small,eq⟩
    refine h ⟨off+i,by omega,?_⟩
    rw [eq,BitVec.add_assoc,BitVec.ofNat_add]
  refine ⟨loaded_write_word map.code value (fun a h => apart a (sep.code a h)),
    loaded_write_word map.helper value (fun a h => apart a (sep.stubCode a h)),?_,?_,?_,?_,?_⟩
  · rw [write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ map.slotRead
  · rw [read64_write64_disjoint _ _ _ _ (fun i h => apart _ (sep.pointer _ ⟨i,h,rfl⟩))]
    exact map.eager
  · rw [write64_bytes]
    unfold Memory.canExec
    rw [writeBytes_allPerm]
    exact map.executable
  · rw [write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ map.read
  · rw [write64_bytes]
    unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact map.write

theorem clock_map_preserved {s : State} {api : Address}
    (map : ClockMap s api s.mem) (sep : ClockSeparate s) :
    ClockMap s api (childState s).mem := by
  have first := map.store sep 0 (by decide) (s.readReg64 (.gpr 29))
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  have frame : ClockMap s api (enterFrame s).mem :=
    first.store sep 8 (by decide) (s.readReg64 .lr)
  have saved19 : ClockMap s api (save19 s).mem := by
    have pair := (frame.store sep 16 (by decide)
      (s.readReg64 (.gpr 19))).store sep 24 (by decide) (s.readReg64 (.gpr 20))
    change ClockMap s api ((((enterFrame s).mem.write64
      (savedBase s + 16) (s.readReg64 (.gpr 19)))).write64 (savedBase s + 16 + 8)
        (s.readReg64 (.gpr 20)))
    rw [BitVec.add_assoc]
    exact pair
  have saved21 : ClockMap s api (save21 s).mem := by
    have pair := (saved19.store sep 32 (by decide)
      (s.readReg64 (.gpr 21))).store sep 40 (by decide) (s.readReg64 (.gpr 22))
    change ClockMap s api ((((save19 s).mem.write64
      (savedBase s + 32) (s.readReg64 (.gpr 21)))).write64 (savedBase s + 32 + 8)
        (s.readReg64 (.gpr 22)))
    rw [BitVec.add_assoc]
    exact pair
  have saved23 : ClockMap s api (save23 s).mem := by
    have pair := (saved21.store sep 48 (by decide)
      (s.readReg64 (.gpr 23))).store sep 56 (by decide) (s.readReg64 (.gpr 24))
    change ClockMap s api ((((save21 s).mem.write64
      (savedBase s + 48) (s.readReg64 (.gpr 23)))).write64 (savedBase s + 48 + 8)
        (s.readReg64 (.gpr 24)))
    rw [BitVec.add_assoc]
    exact pair
  exact saved23

end Now

end Discv5.ShellReceive.MacOS.ARM64
