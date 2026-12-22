import ImportedProofs.Secp256k1Sign.InitBadSaveRISCV64
import ImportedProofs.Secp256k1Sign.InitBadSegmentsRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission)

structure Mounted (s : CPU) : Prop where
  pc : s.pc = keyBase
  stack : s.reg 2 = 917504
  link : s.reg 1 = 2097216
  src : s.reg 10 = 131072
  dst : s.reg 11 = 917712
  perm : SamePermission cpu s
  raw : ∀ q, Outside cpu q → s.mem.rawPerm q = cpu.mem.rawPerm q
  bytes : ∀ q : Addr, 2120944 ≤ q.toNat → q.toNat < 2132872 →
    s.mem.read8 q = contents q.toNat

variable {g : ZeroLoan plan .stage (startCPU cpu)} {u : CPU} {tr : ZeroTrace}

theorem unchanged (run : ZeroRun g 2096 u tr) (q : Addr)
    (lo : 2120944 ≤ q.toNat) (hi : q.toNat < 2132872) :
    (atKey u).mem.read8 q = contents q.toNat := by
  have bound : q.toNat - 2120944 < 11928 := by omega
  have eq : q = 2120944#64 + BitVec.ofNat 64 (q.toNat - 2120944) := by
    apply BitVec.eq_of_toNat_eq
    rw [location (by omega)]
    omega
  have off := outside_stage (b := 2120944) (n := 11928) (by decide) (by decide)
  have keep := (launch.stage.outside run off _ bound).trans (launch.outside _
    (outside_save (b := 2120944) (n := 11928) (by decide) (by decide) _ bound))
  unfold window at keep
  rw [← eq] at keep
  exact keep.trans (cpu_byte _ (Nat.lt_trans hi (by decide : 2132872 < total)))

theorem mounted (run : ZeroRun g 2096 u tr) :
    Mounted (invoke plan.link args .publicKey (atKey u)) := by
  have pos := ZeroRun.resume (r := g) run launch.stage.sitePC
  obtain ⟨site,mem,src,dst⟩ := At.key_call pos
  refine ⟨rfl,(site.invoke_fixed (l := plan.link)).stack,site.link (l := plan.link),?_,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg,atKey] using src
  · simpa (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg,atKey] using dst
  · intro q
    rw [invoke_memory,atKey,mem]
    obtain ⟨_,_,proj,rfl⟩ := run
    exact (opened q).trans (by
      have eq := proj.same q
      rw [invoke_memory] at eq
      exact eq)
  · intro q off
    rw [invoke_memory,atKey,mem]
    exact raw_after run q off
  · intro q lo hi
    rw [invoke_memory]
    exact unchanged run q lo hi

end Discv5.Init.RISCV64.Example
