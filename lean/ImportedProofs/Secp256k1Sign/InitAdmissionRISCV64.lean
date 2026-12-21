import ImportedProofs.Secp256k1Sign.RecordChangePrepareRISCV64
import ImportedProofs.Secp256k1Sign.InitTablePairRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {p : Placement} {layout : TranslatedMemory} {m n : RegisterMachine} {base : Address}

open Discv5.RecordChange.RISCV64

private theorem present {a : Option Addr} {b : Addr} (eq : a.map id = some b) : a = some (a.getD 0) := by
  rw [Option.map_id,id_eq] at eq
  rw [eq]
  rfl

private theorem length_present {a : Option Addr} {b : Addr} (eq : a.map id = some b) :
    a = some (BitVec.ofNat 64 (a.getD 0).toNat) := by
  simpa only [BitVec.ofNat_toNat] using present eq

theorem IdentitySite.loan (h : IdentitySite f s c d)
    (pool : Pool s.mem.read8 f.pool)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .identity s))
    (grant : EntryAccess.Grant p m (EntryAccess.layout m base))
    (pc : base = f.target l .identity) (platform : Boundary p m base) :
    EntryCall p base m s.mem ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  apply h.enter pool map v
  have ready := incoming (s := m) (p := p) (root.symm ▸ h.blank.table) (root.symm ▸ same)
  have payload : input p m = idEntry := by
    obtain ⟨va,sz⟩ := incoming_value v
    exact id_payload (map.labels v pool)
      ((incoming_src v).trans h.key) (congrArg BitVec.toNat ((incoming_len v).trans h.nk))
      (va.trans h.value) (sz.trans (congrArg BitVec.toNat h.nv))
  have valid : (input p m).Valid := by
    rw [payload]
    exact (show Small idEntry by unfold Small; decide).valid
  have ip : m.regs.get? .PC = some base := by rw [pc,v.regs.pc];rfl
  exact EntryAccess.establish grant ready valid ip
    (present (v.regs.gprs 10)) (present (v.regs.gprs 11))
    (length_present (v.regs.gprs 12)) (present (v.regs.gprs 13)) (length_present (v.regs.gprs 14))
    (present (v.regs.gprs 2)) (saved_registers v) (present (v.regs.gprs 1)) platform

theorem PublicSite.loan (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read8 f.pool)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .publicEntry s))
    (grant : EntryAccess.Grant p m (EntryAccess.layout m base))
    (pc : base = f.target l .publicEntry) (platform : Boundary p m base) :
    EntryCall p base m s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  apply h.enter ok pool map v
  have ready := incoming (s := m) (p := p) (root.symm ▸ h.table) (root.symm ▸ same)
  have payload : input p m = publicEntry d := by
    obtain ⟨va,sz⟩ := incoming_value v
    exact secp_payload (map.labels v pool)
      ((incoming_src v).trans h.key) (congrArg BitVec.toNat ((incoming_len v).trans h.nk))
      (va.trans h.value) (sz.trans (congrArg BitVec.toNat h.nv)) h.table ok same
  have valid : (input p m).Valid := by
    rw [payload]
    exact (base_small ok (publicEntry d) (by simp [Init.base])).valid
  have ip : m.regs.get? .PC = some base := by rw [pc,v.regs.pc];rfl
  exact EntryAccess.establish grant ready valid ip
    (present (v.regs.gprs 10)) (present (v.regs.gprs 11))
    (length_present (v.regs.gprs 12)) (present (v.regs.gprs 13)) (length_present (v.regs.gprs 14))
    (present (v.regs.gprs 2)) (saved_registers v) (present (v.regs.gprs 1)) platform

theorem EndpointSite.loan (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .endpoint s))
    (grant : EndpointAccess.Grant p m (EndpointAccess.layout m base))
    (pc : base = f.target l .endpoint) (platform : SetEndpoint.RISCV64.Boundary p m base) :
    EndpointCall p base m s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  apply h.enter config map v
  have ready := incoming (s := m) (p := p) (root.symm ▸ h.table) (root.symm ▸ same)
  have ip : m.regs.get? .PC = some base := by rw [pc,v.regs.pc];rfl
  exact EndpointAccess.establish grant ready ip
    (present (v.regs.gprs 10)) (present (v.regs.gprs 11))
    (present (v.regs.gprs 2)) (saved_registers v) (present (v.regs.gprs 1)) platform

end Discv5.Init.RISCV64
