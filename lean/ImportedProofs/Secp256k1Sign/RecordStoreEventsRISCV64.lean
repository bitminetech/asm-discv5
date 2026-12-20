import ImportedProofs.Secp256k1Sign.RecordTailEventsRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire


def storeSites (l : LinkLayout) (s t : CPU) :=
  (wrapperObservations s (slice l 74 3) ++ fetches .publish l (linkedAddress l),
   wrapperObservations t (slice l 78 1))

theorem zero_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 78 1) = Discv5.Reseed.RISCV64.fetchGranules s.pc 2 ++ [] ++ [] := by
  cases l <;> rfl

theorem store_sites_public {s' t' : CPU} (ip : s.pc = s'.pc) (ptr : s.reg 9 = s'.reg 9)
    (ret : t.pc = t'.pc) : storeSites l s t = storeSites l s' t' := by
  rw [storeSites,storeSites,publish_events,publish_events,zero_events,zero_events,ip,ptr,ret]

theorem store_point {m sig sk} (c : Candidate m s.mem state work x sk sig)
    (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xd8)
    (cur : s.reg 10 = work + 1808 + BitVec.ofNat 64 (wire x sig).length)
    (stack : s.reg 2 + 112 = work) (ptr : s.reg 9 = state)
    (fit : (wire x sig).length ≤ 300) :
    (execute recordGuard s).pc = linkedAddress l + 0xea ∧ (execute recordGuard s).reg 9 = state := by
  have cursor : s.reg 10 = s.reg 2 + 1920 + BitVec.ofNat 64 (wire x sig).length := by
    rw [cur,← stack,BitVec.add_assoc (s.reg 2)];rfl
  obtain ⟨_,_,_,st,guard⟩ := final_guard c code pc cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,_⟩
  · omega
  exact ⟨ip,st.trans ptr⟩

end Discv5.RecordBuild.RISCV64
