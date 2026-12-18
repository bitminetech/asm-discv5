import Proofs.Discv5DeriveKeysX86_64Outer

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

def failureTrace (t : Cpu) : List Event :=
  parentTrace statusBranch t ++ parentTrace statusFallback (execute statusBranch t) ++
    parentTrace leave (statusRoute t)

def finishTrace (t : Cpu) : List Event :=
  parentTrace publishCode t ++ parentTrace successJump (written t) ++
    parentTrace leave (successTail t)

theorem Wrapper.test (w : Wrapper layout s a) (r : AfterECDH s t) :
    LinkedReplay (family s.rip layout) a t (parentTrace statusBranch t) (execute statusBranch t) := by
  apply path_replay (status_checked layout).1 r.pc (w.resident r.outside) w.code
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [r.branch w.branch]
    exact r.live

theorem Wrapper.accept (w : Wrapper layout s a) (r : AfterECDH s t)
    (ok : ecdhStatus (inputs s) = 0) :
    LinkedReplay (family s.rip layout) a t (parentTrace statusBranch t) (statusRoute t) := by
  rw [statusRoute, if_pos (r.accepted.mpr ok)]
  exact w.test r

theorem Wrapper.failure (w : Wrapper layout s a) (r : AfterECDH s t)
    (bad : ecdhStatus (inputs s) ≠ 0) (ready : ReadyToLeave s (statusRoute t))
    (done : Completed s (rejection t)) :
    LinkedReplay (family s.rip layout) a t (failureTrace t) (rejection t) := by
  have first := w.test r
  have image := first.keeps_code ⟨w.code.code, w.code.separate⟩ (w.resident r.outside)
  have path : statusRoute t = execute statusFallback (execute statusBranch t) :=
    if_neg (mt r.accepted.mp bad)
  have pc : (execute statusBranch t).rip = s.rip + 434#64 := by
    rw [r.branch w.branch, if_neg bad]
  have second : LinkedReplay (family s.rip layout) a (execute statusBranch t)
      (parentTrace statusFallback (execute statusBranch t)) (statusRoute t) := by
    rw [path]
    exact path_replay (status_checked layout).2.2 pc image w.code
      ⟨⟨[], rfl, by simp⟩, trivial⟩ (path ▸ ready.live)
  exact (first.append second).append (leave_replay ready.pc
    (second.keeps_code ⟨w.code.code, w.code.separate⟩ image) w.code (w.grants.leaveData ready) done.live)

theorem Wrapper.finish (w : Wrapper layout s a) (h : Active s t)
    (pc : t.rip = s.rip + 383#64) (put : Published t (written t))
    (ready : ReadyToLeave s (successTail t)) (done : Completed s (execute leave (successTail t))) :
    LinkedReplay (family s.rip layout) a t (finishTrace t) (execute leave (successTail t)) := by
  have first := path_replay (publish_checked layout) pc (w.resident h.outside) w.code
    (w.grants.publishData h) put.live
  have image := first.keeps_code ⟨w.code.code, w.code.separate⟩ (w.resident h.outside)
  have next : (written t).rip = s.rip + 432#64 := by
    rw [put.pc, pc, BitVec.add_assoc]; rfl
  have second := path_replay (status_checked layout).2.1 next image w.code
    ⟨⟨[], rfl, by simp⟩, trivial⟩ ready.live
  exact (first.append second).append (leave_replay ready.pc
    (second.keeps_code ⟨w.code.code, w.code.separate⟩ image) w.code (w.grants.leaveData ready) done.live)

end Discv5.DeriveKeys.X86_64
