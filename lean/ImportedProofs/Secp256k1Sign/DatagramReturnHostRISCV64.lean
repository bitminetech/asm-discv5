import ImportedProofs.Secp256k1Sign.DatagramCallerFrameRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager
  NativeEffects SamePermission)

open Discv5.Reseed.RISCV64 (PeerPlatform Populated)

/-- Hardware resources used by the wrapper's own loads after a child
    returns. The register file has a slot for every GPR. The platform
    supplies translation and instruction fetch for this physical CPU. -/
structure ReturnHost (r : Runtime layout ordinary) (n : RegisterMachine) : Prop where
  slots : Populated n
  platform : PeerPlatform layout ordinary n r.initial

/-- Begin the epilogue with the actual returned machine. Only the origin
    for the platform's RAM and control invariants changes. -/
def ReturnHost.runtime (host : ReturnHost r n) : Runtime layout ordinary :=
  { r with entered := n, platform := host.platform }

variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

theorem ParentFrame.resume_handler (f : ParentFrame r m s)
    (site : Entered r.link r.initial.pc (frameSP r.initial) b i msg place m)
    (back : OnPing.RISCV64.Returned m n) (host : ReturnHost r n)
    (mapping : ∀ q, ParentByte r q → layout.observed q → layout.backing q = place.physical q)
    (kept : ∀ q, ParentByte r q → layout.observed q →
      (PacketEncode.RISCV64.ramView place n).read8 q = (PacketEncode.RISCV64.ramView place m).read8 q)
    (access : SafeOperands (rejoin msg.destination (projection layout n s)) .exit) :
    Tail host.runtime msg.destination n (projection layout n s) := by
  have before := f.here
  have pc : n.regs.get? .PC = some (resume r.initial.pc msg.destination) := by
    rw [back.pc,LogDistance.RISCV64.link,site.back,Option.getD_some]
  have top := back.sp.trans site.stack
  have keep (q : Addr) (hit : ParentByte r q) :
      (projection layout n s).mem.read8 q = s.mem.read8 q := by
    change (projectedMemory layout n s.mem).read8 q = _
    by_cases seen : layout.observed q
    · rw [projected_read seen,← before.mapped.ram _ seen,mapping q hit seen]
      exact kept q hit seen
    · classical
      simp [projectedMemory,Arm64.Memory.read8,seen]
  have same : SamePermission s (projection layout n s) :=
    fun q => (projected_permissions_rwx layout n s.mem q).symm
  have regs : RegistersAgree n (projection layout n s) := by
    refine ⟨?_,?_⟩
    · change n.regs.get? .PC = some ((n.regs.get? .PC).getD 0)
      rw [pc]
      rfl
    · intro j
      unfold projection
      rw [projected_reg]
      have present := host.slots j
      cases found : readGpr n j with
      | none => simp [found] at present
      | some => rfl
  refine ⟨⟨before.loaded.retained same (fun j hj => keep _ (.inr ⟨j,hj,rfl⟩)),
    ⟨regs,fun _ seen => (projected_read seen).symm⟩,fun _ _ => rfl,
    fun q => (before.permission q).trans (same q),
    fun q hq old => projection_eager layout n s.mem q (before.eager q hq old),
    RAMFrame.refl _ _,NativeEffects.refl _,?_,?_⟩,Option.some.inj (regs.pc.symm.trans pc),?_,
    fun j hj => (keep _ (.inl ⟨j,hj,rfl⟩)).trans (f.saved j hj),access⟩
  · have gp : readGpr n 3 = readGpr m 3 := congrArg (Option.map id) (congrArg Prod.fst back.fixed)
    exact (Option.some.inj ((regs.gprs 3).symm.trans (gp.trans (before.mapped.regs.gprs 3)))).trans before.gp
  · have tp : readGpr n 4 = readGpr m 4 := congrArg (Option.map id) (congrArg Prod.snd back.fixed)
    exact (Option.some.inj ((regs.gprs 4).symm.trans (tp.trans (before.mapped.regs.gprs 4)))).trans before.tp
  · have sp : readGpr n 2 = some (frameSP r.initial) := by
      change (n.regs.get? .x2).map id = _
      simp only [Option.map_id,top,id_eq]
    exact Option.some.inj ((regs.gprs 2).symm.trans sp)

end Discv5.OnDatagram.RISCV64
