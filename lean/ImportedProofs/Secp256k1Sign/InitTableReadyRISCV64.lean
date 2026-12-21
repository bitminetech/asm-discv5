import ImportedProofs.Secp256k1Sign.InitTableAccessRISCV64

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

theorem IdentitySite.enter (h : IdentitySite f s c d)
    (pool : Pool s.mem.read8 f.pool)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .identity s))
    (entry : Entry p m base) :
    EntryCall p base m s.mem ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  refine ⟨entry,incoming (root.symm ▸ h.blank.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  obtain ⟨va,sz⟩ := incoming_value v
  exact id_payload (map.labels v pool)
    ((incoming_src v).trans h.key) (congrArg BitVec.toNat ((incoming_len v).trans h.nk))
    (va.trans h.value) (sz.trans (congrArg BitVec.toNat h.nv))

theorem PublicSite.enter (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read8 f.pool)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .publicEntry s))
    (entry : Entry p m base) :
    EntryCall p base m s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  refine ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  obtain ⟨va,sz⟩ := incoming_value v
  exact secp_payload (map.labels v pool)
    ((incoming_src v).trans h.key) (congrArg BitVec.toNat ((incoming_len v).trans h.nk))
    (va.trans h.value) (sz.trans (congrArg BitVec.toNat h.nv)) h.table ok same

open Discv5.SetEndpoint.RISCV64 (endpointRegion family port endpointAddress)

theorem EndpointSite.read (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .endpoint s))
    : Endpoint (view p m).byteAt (endpointAddress m) (family p m) (port p m) c := by
  have ptr : endpointAddress m = f.config + 80 := (incoming_src v).trans h.source
  have addr (i : Nat) (hi : i < 32) :
      layout.observed (f.config + 80 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,show (80 : Addr) = BitVec.ofNat 64 80 from rfl,← BitVec.ofNat_add]
    exact map.config _ (by omega)
  have portAt : Visible layout (f.config + 80) 8 := fun i hi => addr i (by omega)
  have tagAt : Visible layout (f.config + 80 + 8#64) 8 := by
    intro i hi
    rw [BitVec.add_assoc (f.config + 80),← BitVec.ofNat_add]
    exact addr _ (by omega)
  rw [family,port,ptr,map.word v tagAt,map.word v portAt,invoke_memory]
  refine ⟨config.endpoint.tag,config.endpoint.number,?_⟩
  intro j hj
  have seen : layout.observed (f.config + 80 + 16#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc (f.config + 80),← BitVec.ofNat_add]
    exact addr _ (by omega)
  have keep := map.bytes v seen
  rw [invoke_memory] at keep
  exact keep.trans (config.endpoint.bytes j hj)

theorem EndpointSite.enter (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .endpoint s))
    (entry : SetEndpoint.RISCV64.Entry p m base) :
    EndpointCall p base m s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have same : Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
    map.prior v
  exact ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),
    endpoint_payload (h.read config map v)⟩

end Discv5.Init.RISCV64
