import ImportedProofs.Discv5RandomX86_64.Prologue

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (move move_step dataOwned_nil)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem public_pc {base sha d authority orig}
    (entry : Entry base sha d orig authority) (off : Nat) (fits : off < extent) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  entry.baseCanonical _ (Or.inl (Or.inl (caller_region_contains_offset _ entry.programValid _ fits)))

def tests : List Site := [⟨23,testCount,[]⟩,⟨26,branchZero,[]⟩]

def backs : List Site := [⟨160,move .rbp .rdi,[]⟩,⟨163,⟨.jmp (.rel (-145#64)),5⟩,[]⟩]

theorem tests_path {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (live : s.ms = none) (forward : s.flags.df = false)
    (pc : s.rip = base + 23#64) (loaded : Loaded base d s.mem) :
    Path base d s (tests.map (Site.event base)) (testResult s) ∧
      Audited (scope base sha orig) (tests.map (Site.event base)) := by
  apply linear_path entry s tests loaded
  have decoded := linked_branch (UInt8.ofNat (d.toNat / 256^0))
    (UInt8.ofNat (d.toNat / 256)) (UInt8.ofNat (d.toNat / 256^2)) (UInt8.ofNat (d.toNat / 256^3))
  rw [← linked_image] at decoded
  have dec0 : decode (image d) 23 = some testCount :=
    linked_at (instructions := [testCount,branchZero]) decoded 0 23 rfl rfl
  have dec1 : decode (image d) 26 = some branchZero :=
    linked_at (instructions := [testCount,branchZero]) decoded 1 26 rfl rfl
  have next := tested_step s live
  have nextPC : (step testCount s).rip = base + 26#64 := by
    simp [next,tested,pc,BitVec.add_assoc]
  have nextLive : (step testCount s).ms = none := by rw [next]; exact live
  have nextDF : (step testCount s).flags.df = false := by rw [next]; exact forward
  exact ⟨live,forward,Or.inl (.scalar ⟨.bin .test .q (.reg .r12) (.reg .r12),rfl⟩),
    pc,by decide,dec0,by decide,rfl,dataOwned_nil _,nextLive,nextDF,
    Or.inl (.scalar ⟨.branch .e 136,rfl⟩), nextPC,by decide,dec1,by decide,rfl,dataOwned_nil _,True.intro⟩

theorem backs_path {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (live : s.ms = none) (forward : s.flags.df = false)
    (pc : s.rip = base + 160#64) (loaded : Loaded base d s.mem) :
    Path base d s (backs.map (Site.event base)) (run back s) ∧
      Audited (scope base sha orig) (backs.map (Site.event base)) := by
  apply linear_path entry s backs loaded
  have decoded := linked_back (UInt8.ofNat (d.toNat / 256^0))
    (UInt8.ofNat (d.toNat / 256)) (UInt8.ofNat (d.toNat / 256^2)) (UInt8.ofNat (d.toNat / 256^3))
  rw [← linked_image] at decoded
  have dec0 := linked_at decoded 0 160 (by rfl) (i := move .rbp .rdi) (by rfl)
  have dec1 := linked_at decoded 1 163 (by rfl) (i := ⟨.jmp (.rel (-145#64)),5⟩) (by rfl)
  have nextPC : (step (move .rbp .rdi) s).rip = base + 163#64 := by
    simp [move_step s live,pc,BitVec.add_assoc]
  have nextLive : (step (move .rbp .rdi) s).ms = none := by rw [move_step s live]; exact live
  have nextDF : (step (move .rbp .rdi) s).flags.df = false := by rw [move_step s live]; exact forward
  exact ⟨live,forward,supports_move ..,pc,by decide,dec0,by decide,move_access ..,dataOwned_nil _,
    nextLive,nextDF,Or.inl (.scalar ⟨.jump (-145#64),rfl⟩),nextPC,by decide,dec1,by decide,
    rfl,dataOwned_nil _,True.intro⟩

end Discv5.Random.X86_64
