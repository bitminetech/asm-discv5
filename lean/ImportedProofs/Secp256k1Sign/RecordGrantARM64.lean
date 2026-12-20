import ImportedProofs.Secp256k1Sign.RecordAdvanceARM64
import Proofs.ARM64.ImportedCellFrame

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_outside)
open Discv5.RLPBytes.ARM64 (ImageLoaded code continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

def startOff : Part → Address
  | .key => 0x3c
  | .value => 0x48

def resume (base : Address) (part : Part) := base + startOff part + 12

structure LoopGrant (l : LinkLayout) (base state work : Address) (m : Memory) : Prop extends Space state work where
  stackAligned : work.toNat % 16 = 0
  readable : ∀ q, (⟨state,2096⟩ : Region).Contains q → m.canRead q 1 = true
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → m.canWrite q 1 = true
  loaded : ImageLoaded (target l base .key) m
  valid : (⟨target l base .key,128⟩ : Region).Valid
  separate : (⟨target l base .key,128⟩ : Region).Disjoint ⟨work,2112⟩
  back : ∀ part, (resume base part).toNat % 4 = 0 ∧
    ¬(⟨target l base .key,128⟩ : Region).Contains (resume base part) ∧
    m.canExec (resume base part) 4 = true

variable {l : LinkLayout} {base state work : Address} {m : Memory} {s t : State}
    {x : Input} {i : Nat} {e : EntrySet.Entry} {part : Part}

theorem LoopGrant.write (g : LoopGrant l base state work m) (off : Nat) (bs : Bytes)
    (fit : off + bs.length ≤ 2112) :
    LoopGrant l base state work (m.writeBytes (work + BitVec.ofNat 64 off) bs) := by
  let p := work + BitVec.ofNat 64 off
  have read (a : Address) (h : m.canRead a 1 = true) : (m.writeBytes p bs).canRead a 1 = true := by
    suffices ∀ (n : Memory) (atPtr : Address) (ys : Bytes), n.canRead a 1 = true →
        (n.writeBytes atPtr ys).canRead a 1 = true from this _ _ _ h
    intro n atPtr ys
    induction ys generalizing n atPtr with
    | nil => exact id
    | cons b ys ih => exact fun ok => ih _ _ (canRead_write8 n atPtr b _ _ ok)
  refine ⟨g.toSpace,g.stackAligned,fun q h => read q (g.readable q h),?_,?_,g.valid,g.separate,?_⟩
  · intro q h
    exact (writeBytes_allPerm _ _ _ _ _ _).trans (g.writable q h)
  · intro j
    obtain ⟨aligned,exec,bytes⟩ := g.loaded j
    refine ⟨aligned,(writeBytes_allPerm _ _ _ _ _ _).trans exec,?_⟩
    apply Eq.trans _ bytes
    apply read32_of_cells
    intro k
    apply writeBytes_outside
    rintro ⟨n,hn,bad⟩
    apply g.separate (target l base .key + BitVec.ofNat 64 (4 * j.val) + BitVec.ofNat 64 k.val)
    · rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact offset_in g.valid (by omega)
    · rw [bad,BitVec.add_assoc,← BitVec.ofNat_add]
      exact offset_in g.workValid (by omega)
  · intro part
    obtain ⟨aligned,outside,exec⟩ := g.back part
    exact ⟨aligned,outside,(writeBytes_allPerm _ _ _ _ _ _).trans exec⟩

theorem LoopGrant.read_size (g : LoopGrant l base state work s.mem)
    (it : Iteration x i e) (which : Part) (ptr : s.readReg64 .x22 = location state i) :
    s.mem.canRead (which.sizeAddress (s.readReg64 .x22)) 1 = true := by
  have within := (it.part which).2.2.2
  rw [ptr,Part.sizeAddress,location,BitVec.add_assoc,← BitVec.ofNat_add]
  exact g.readable _ (offset_in g.stateValid (by omega))

theorem LoopGrant.window (g : LoopGrant l base state work s.mem)
    (pc : s.pc = base + startOff part) (live : s.status = .Running) (stack : s.sp = work)
    (prep : FieldArgs l base part s t) : FieldWindow state work t := by
  have dest : t.pc = target l base .key := by rw [prep.targetPC];cases part <;> rfl
  have ret : continuation t = resume base part := by rw [continuation,prep.link,pc];rfl
  obtain ⟨aligned,outside,exec⟩ := g.back part
  refine ⟨g.toSpace,prep.live.trans live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [prep.stack,stack];exact g.stackAligned
  · rw [dest,prep.memory];exact g.loaded
  · rw [code,dest];exact g.valid
  · rw [code,dest];exact g.separate
  · rw [prep.memory];exact g.readable
  · rw [prep.memory];exact g.writable
  · rw [ret];exact aligned
  · rw [code,dest,ret];exact outside
  · rw [ret,prep.memory];exact exec

end Discv5.RecordBuild.ARM64
