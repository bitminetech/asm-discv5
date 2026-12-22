import ImportedProofs.Secp256k1Sign.DatagramEmptyDeploymentRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}
open Discv5.RISCV64.UserRAM (Resident resident)
open Discv5.PacketDecode.RISCV64 (Deployment copySites resumePC LoadPlatform authBase loadBEAddress)
open Discv5.RISCV64.UserRAM (Scalar unmasked mode)
open Discv5.RISCV64.LinuxRAM (OrdinaryRead)
open Discv5.LoadBE.RISCV64 (EnvironmentSame LinuxBoundary textRegion byteLoan)
open Discv5.Reseed.RISCV64 (readView)
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

variable {n : RegisterMachine}

theorem load_board (b : Board m) (h : EnvironmentSame m n) : Board n := by
  cases b
  constructor <;> rw [h.protectedRegisters _ (by decide)] <;> assumption

theorem load_read {a : Addr} {w : Nat} {x : MemoryAccessType mem_payload}
    (b : Board m) (r : Resident m) (v : VirtualState decoder.layout m s)
    (env : EnvironmentSame m n) (pos : 0 < w) (small : w ≤ 8)
    (align : a.toNat % w = 0) (kind : Scalar x)
    (p : ∀ i < w, loan.protected (a + BitVec.ofNat 64 i)) :
    OrdinaryRead (readView s.mem loan.protected loan.protected) n a w x := by
  have h := allowed _ (p 0 pos)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
  change a.toNat < 4194304 at h
  have ready := Discv5.RISCV64.UserRAM.read (load_board b env) (a := a) (n := w)
    ⟨pos,by omega⟩ align kind (readView s.mem loan.protected loan.protected)
  obtain ⟨tr,read⟩ := ready (by
    intro j hj
    have q := p j hj
    have present := r _ (allowed _ q)
    have eq := v.ram _ q
    change m.mem[(a + BitVec.ofNat 64 j).toNat]?.getD 0 = _ at eq
    change _ = some (s.mem.read8 _)
    rw [env.memory,← eq]
    cases cell : m.mem[(a + BitVec.ofNat 64 j).toNat]? with
    | none => rw [cell] at present;contradiction
    | some _ => rfl)
  exact ⟨a,tr,read⟩

theorem load_grant (q) (h : (textRegion 0x411c0).Contains q) : loan.protected q :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

theorem load_ram (b : Board m) (r : Resident m) (v : VirtualState decoder.layout m s)
    (arg : Addr) (grant : ∀ q, (byteLoan arg 8).Contains q → loan.protected q) :
    LinuxBoundary (readView s.mem loan.protected loan.protected) m
      (textRegion 0x411c0) (byteLoan arg 8) := by
  refine ⟨b.user,?_,?_,?_,?_,?_,load_grant,grant⟩
  · intro t kept
    have board := load_board b kept
    exact ⟨run_currentlyEnabled_zca t board.misa,(Discv5.RISCV64.UserRAM.decode board).landing⟩
  · intro t kept a w widths span aligned
    rcases widths with rfl|rfl
    all_goals
      exact load_read b r v kept (by decide) (by decide) aligned (.inr (.inr rfl))
        (fun j hj => load_grant _ (span j hj))
  · intro t kept a h
    apply load_read b r v kept (by decide) (by decide) (Nat.mod_one a.toNat) (.inl rfl)
    intro i hi
    have eq : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact grant a h
  · intro t kept a _
    exact unmasked (load_board b kept) a _ (.inl rfl)
  · intro t kept
    have board := load_board b kept
    exact ⟨_,_,board.status,rfl,mode board⟩

end Discv5.OnDatagram.RISCV64.Example
