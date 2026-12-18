import ImportedProofs.Discv5OnHandshake.ARM64PutInputs

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedARM64
open Arm64 (State)
open Bucket.ARM64 (stack)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

open SessionPut.ARM64 (copyTarget)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

abbrev putPC := SessionPut.ARM64.sitePC

structure PutHost (l : Layout) (entry ret : Word) (s : State) (text : Word → Prop) : Prop where
  image : SessionPut.ARM64.ImageLoaded entry s.mem
  own : ∀ i j, j < 4 → text (putPC entry i + BitVec.ofNat 64 j)
  stops : ∀ i, putPC entry i ≠ ret
  find : SendMessage.ARM64.FindHost l text (findEntryProxy entry s)
  findStop : ¬SessionFind.ARM64.CodeRegion (findEntryProxy entry s) ret
  copy : Copy.ARM64.ImageLoaded (copyTarget entry) s.mem
  copyValid : (Baseline.Region.mk (copyTarget entry) 48).Valid
  copyOutside : ¬Copy.ARM64.Within (copyTarget entry) 48 ret
  copies : ∀ a, Copy.ARM64.Within (copyTarget entry) 48 a → text a
  copyReturn : ∀ i ∈ ([39,43] : List SessionPut.ARM64.Site),
    ¬Copy.ARM64.Within (copyTarget entry) 48 (putPC entry i)
  separate : ∀ a, text a → ¬l.stack.Contains a ∧ ¬l.stateArea.Contains a
  write : ∀ a, l.stateArea.Contains a ∨ l.stack.Contains a → s.mem.canWrite a 1 = true

variable {text : Word → Prop} {entry ret a : Word}

theorem PutHost.read_at (host : PutHost l entry ret s text) {n off width : Nat}
    (w : Within ⟨a,n⟩ l.scratch) (fit : off + width ≤ n) :
    s.mem.canRead (a + BitVec.ofNat 64 off) width = true :=
  caller_region_read _ _ w.1 (fun b hb => host.find.read b (.inr (.inr (.inl (w.2 b hb)))))
    off width fit

theorem PutHost.write_at (host : PutHost l entry ret s text) {n off width : Nat}
    (w : Within ⟨a,n⟩ l.stateArea) (fit : off + width ≤ n) :
    s.mem.canWrite (a + BitVec.ofNat 64 off) width = true :=
  caller_region_write _ _ w.1 (fun b hb => host.write b (.inl (w.2 b hb))) off width fit

theorem PutHost.spill (host : PutHost l entry ret s text) (st : PutStack l entry s)
    (j : Nat) (hj : j < 12) :
    s.mem.canRead ((Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*j)) 8 = true ∧
    s.mem.canWrite ((Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*j)) 8 = true :=
  ⟨caller_region_read s.mem _ st.upper.1 (fun b h => host.find.read _ (.inl (st.upper.2 b h)))
      (8*j) 8 (by change 8*j+8 ≤ 96; omega),
    caller_region_write s.mem _ st.upper.1 (fun b h => host.write _ (.inr (st.upper.2 b h)))
      (8*j) 8 (by change 8*j+8 ≤ 96; omega)⟩

theorem put_links (entry : Word) :
    putPC entry 38 + (-7112#64) = copyTarget entry ∧
    putPC entry 42 + (-7128#64) = copyTarget entry ∧
    putPC entry 38 + 4#64 = putPC entry 39 ∧
    putPC entry 42 + 4#64 = putPC entry 43 := by
  unfold putPC SessionPut.ARM64.sitePC
  simp only [BitVec.add_assoc,copyTarget,BitVec.sub_eq_add_neg]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Discv5.OnHandshake.ARM64
