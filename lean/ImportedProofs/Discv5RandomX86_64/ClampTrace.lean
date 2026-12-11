import ImportedProofs.Discv5RandomX86_64.Prologue

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (move move_step dataOwned_nil)
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def clampSites : List Site :=
  [⟨135,⟨.mov .d (.reg .rcx) (.imm 32),5⟩,[]⟩,
   ⟨140,⟨.bin .cmp .q (.reg .r12) (.reg .rcx),3⟩,[]⟩,
   ⟨143,selectSize,[]⟩, ⟨147,⟨.bin .sub .q (.reg .r12) (.reg .rcx),3⟩,[]⟩,
   ⟨150,move .rdi .rbp,[]⟩, ⟨153,digestPointer,[]⟩]

theorem clamp_linear {base sha d authority orig s} (_entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 135#64) :
    Linear base d (scope base sha orig) s clampSites := by
  have decoded := linked_clamp (UInt8.ofNat (d.toNat/256^0))
    (UInt8.ofNat (d.toNat/256)) (UInt8.ofNat (d.toNat/256^2)) (UInt8.ofNat (d.toNat/256^3))
  rw [← linked_image] at decoded
  have atSite (idx pos : Nat) (i : Instr)
      (loc : ((offsets.drop 30).take 6)[idx]? = some pos) (ins : clamp[idx]? = some i) :
      decode (image d) pos = some i := linked_at decoded idx pos loc ins
  have loadSupported : Supported ⟨.mov .d (.reg .rcx) (.imm 32),5⟩ :=
    Or.inl (.scalar ⟨.mov .d (.reg .rcx) (.imm 32),rfl⟩)
  have cmpSupported : Supported ⟨.bin .cmp .q (.reg .r12) (.reg .rcx),3⟩ :=
    Or.inl (.scalar ⟨.bin .cmp .q (.reg .r12) (.reg .rcx),rfl⟩)
  have subSupported : Supported ⟨.bin .sub .q (.reg .r12) (.reg .rcx),3⟩ :=
    Or.inl (.scalar ⟨.bin .sub .q (.reg .r12) (.reg .rcx),rfl⟩)
  have leaSupported : Supported digestPointer :=
    Or.inl (.scalar ⟨.lea .q .rsi (Discv5.Reseed.X86_64.adr .rsp 64),rfl⟩)
  simp only [clampSites,Linear]
  refine ⟨?_,?_,loadSupported,?_,by decide,atSite 0 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,cmpSupported,?_,by decide,atSite 1 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,Or.inr (show selectSize = selectSize from rfl),?_,by decide,atSite 2 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,subSupported,?_,by decide,atSite 3 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_move _ _,?_,by decide,atSite 4 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,leaSupported,?_,by decide,atSite 5 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  exact True.intro
  all_goals first
    | (unfold accesses; rfl)
    | rfl
    | (try unfold selectSize
       repeat' first
        | rw [load_size _ (by exact live)]
        | rw [compare_size _ (by exact live)]
        | rw [choose_size _ (by exact live)]
        | rw [subtract_size _ (by exact live)]
        | rw [move_step _ (by exact live)]
       first | rfl | simp [pc,live,forward,Flags.sub,Flags.fromResult,BitVec.add_assoc])

theorem clamp_path {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 135#64)
    (loaded : Loaded base d s.mem) :
    Path base d s (clampSites.map (Site.event base)) (clamped s) ∧
      Audited (scope base sha orig) (clampSites.map (Site.event base)) :=
  linear_path entry s _ loaded (clamp_linear entry live forward pc)

end Discv5.Random.X86_64
