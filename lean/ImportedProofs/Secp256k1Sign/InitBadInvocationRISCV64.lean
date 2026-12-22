import ImportedProofs.Secp256k1Sign.InitBadChildRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission projected_permissions projectedMemory)
variable {s t : CPU} {m n : RegisterMachine} {e : Edge} {r : Block} {xs : History} {ys : Callees}

theorem ready (stable : Preserved ordinary entered m) : Board m ∧ Resident m :=
  ⟨(machine_board cpu total).transfer stable.system,(resident cpu).retain stable.frame⟩

theorem gate_info (call : Gate boot xs ys s e m) : Track s ∧ Board m ∧ Resident m := by
  obtain ⟨_,path,jump⟩ := call.before
  exact ⟨tracked path,ready ((path.preserved common).trans jump.1)⟩

theorem possible (call : Gate boot xs ys s e m) : e = .stage ∨ e = .publicKey :=
  (gate_info call).1.edge call.sitePC

def platform : Platform boot where
  ram := by
    intro xs ys s m path
    obtain ⟨board,res⟩ := ready (path.preserved common)
    exact (backing (tracked path).perm res).platform board fun _ h =>
      Nat.lt_trans h (by decide : 1048576 < total)
  data := by
    rintro xs ys s r ⟨m,path⟩ loc
    exact (tracked path).data loc
  peer := fun _ _ => none

def hardware : Hardware boot where
  toPlatform := platform
  zero := by
    intro xs ys s m e h site
    rcases site with rfl|rfl
    · obtain ⟨track,board,res⟩ := gate_info h
      have eq := track.stage h.sitePC.pc
      subst s
      exact ⟨zero_loan h.view board res,rfl⟩
    · rcases possible h with bad|bad <;> contradiction
  key := by
    intro xs ys s m h
    obtain ⟨track,board,res⟩ := gate_info h
    exact ⟨access (track.key h.sitePC.pc) h.view board res,rfl,rfl,rfl⟩
  copy := by
    intro xs ys s m e h site
    rcases site with rfl|rfl <;> rcases possible h with bad|bad <;> contradiction
  expand := by
    intro xs ys s m h
    rcases possible h with bad|bad <;> contradiction
  digest := by
    intro xs ys s m h
    rcases possible h with bad|bad <;> contradiction
  entropy := by
    intro xs ys s m h
    rcases possible h with bad|bad <;> contradiction
  entry := by
    intro xs ys s m e h site
    rcases site with rfl|rfl <;> rcases possible h with bad|bad <;> contradiction
  endpoint := by
    intro xs ys s m h
    rcases possible h with bad|bad <;> contradiction
  sign := by
    intro xs ys s m d h ok
    exact False.elim (impossible ok)

def parameters : Parameters := ⟨args,plan,tablePlan,ordinary,common⟩

def invocation : Invocation parameters := ⟨config,boot,hardware⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem witness : ∃ z, Ran invocation z ∧ Agrees invocation z ∧ Returns invocation z ∧
    Safe invocation z ∧ Bounded invocation z ∧ z.out.reg 10 = 2 := by
  obtain ⟨z,h,agree⟩ := invocation.run
  refine ⟨z,h,agree,h.returns,h.safe,h.bounded,?_⟩
  have bad : invocation.config.scalar = none := invalid
  have status := agree.status
  have ref : reference invocation.config = (2,none) := by rw [reference,bad]
  rw [ref] at status
  exact status

end Discv5.Init.RISCV64.Example
