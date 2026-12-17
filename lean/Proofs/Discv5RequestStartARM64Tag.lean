import Proofs.Discv5RequestStartARM64Deadline

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def idTrace (base work root slot : Address) : List Access :=
  [⟨sitePC base 33,some (work+8,8),none⟩,⟨sitePC base 34,some (root+176,8),none⟩,
   mark base 35,⟨sitePC base 36,none,some (root+176,8)⟩,⟨sitePC base 37,none,some (slot+104,8)⟩]

def tagged (base root slot prev : Address) (s : State) :=
  let t := update s 9 root (sitePC base 34)
  let u := update t 10 prev (sitePC base 35)
  let v := update u 10 (prev+1) (sitePC base 36)
  let w := putWord v (sitePC base 37) (root+176) (prev+1)
  putWord w (sitePC base 38) (slot+104) (prev+1)

theorem id_run {initial s : State} {work root slot prev : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (arg : s.readReg64 (.gpr 28) = work) (dst : s.readReg64 (.gpr 23) = slot)
    (read : s.mem.canRead (work+8) 8 = true) (state : s.mem.read64 (work+8) = root)
    (get : s.mem.canRead (root+176) 8 = true) (counter : s.mem.read64 (root+176) = prev)
    (write : s.mem.canWrite (root+176) 8 = true) (grant : s.mem.canWrite (slot+104) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (root+176 + BitVec.ofNat 64 z))
    (away : ∀ z < 8, ¬(callerCode initial).Contains (slot+104 + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (idTrace initial.pc work root slot)
        (tagged initial.pc root slot prev s) ∧ Cursor initial 38 (tagged initial.pc root slot prev s) := by
  let t := update s 9 root (sitePC initial.pc 34)
  let u := update t 10 prev (sitePC initial.pc 35)
  obtain ⟨a,ct⟩ := cur.load (j := 34) entry 9 28 8 (work+8) root (by decide) (by rw [arg]) state rfl rfl read
  obtain ⟨b,cu⟩ := ct.load (j := 35) entry 10 9 176 (root+176) prev (by decide) rfl counter rfl rfl get
  obtain ⟨d,cv⟩ := cu.reg (j := 36) entry 10 (prev+1) (add_imm initial.pc u (.gpr 10) (.gpr 10) 1) rfl rfl
  obtain ⟨e,cw⟩ := cv.store (j := 37) entry 10 9 176 (root+176) (prev+1) rfl rfl rfl rfl write sep
  have allow : (s.mem.write64 (root+176) (prev+1)).canWrite (slot+104) 8 = true := by
    rw [Discv5.Bucket.ARM64.write64_bytes]
    unfold Memory.canWrite
    rwa [Discv5.Copy.ARM64.writeBytes_allPerm]
  obtain ⟨f,cz⟩ := cw.store (j := 38) entry 10 23 104 (slot+104) (prev+1)
    (congrArg (· + 104) dst) rfl rfl rfl allow away
  exact ⟨a.append (b.append (d.append (e.append f))),cz⟩

end Discv5.RequestStart.ARM64
