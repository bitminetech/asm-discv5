import Proofs.Discv5ShellCloseX86_64WindowsExecute

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Request Completion Lifecycle)
open Discv5.ShellClose.Linux (closed)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500

private theorem grantAt {r : Region} {p : Val} {grant : Val → Prop}
    (span : Span grant r.base r.size) (inside : r.Contains p) : canonical p = true ∧ grant p := by
  let off := p.toNat - r.base.toNat
  have fit : off < r.size := by obtain ⟨_, _⟩ := inside; dsimp [off]; omega
  have address : r.base + BitVec.ofNat 64 off = p := by
    apply BitVec.eq_of_toNat_eq
    have high := p.isLt
    obtain ⟨lo, hi⟩ := inside
    have sum : r.base.toNat + off = p.toNat := by dsimp [off]; omega
    have offFit : off < 2^64 := by dsimp [off]; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFit, sum,
      Nat.mod_eq_of_lt high]
  obtain ⟨allowed, canonical⟩ := span off fit
  rw [address] at canonical allowed
  exact ⟨canonical, allowed⟩

private theorem noAccess {rs : List Region} {grant : Val → Prop} : Access rs grant none := by
  simp [Access]

private theorem allowedSpan {rs : List Region} {grant : Val → Prop} {r : Region}
    {a : Val} {width : Nat} (member : r ∈ rs)
    (whereAt : ∀ i < width, r.Contains (a + BitVec.ofNat 64 i))
    (allowed : ∀ x, r.Contains x → canonical x = true ∧ grant x) :
    Access rs grant (some (a, width)) := by
  intro p n eq
  cases eq
  exact ⟨r, member, fun j fit => ⟨whereAt j fit, allowed _ (whereAt j fit)⟩⟩

private theorem siteGrant {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (site : Site) {reads writes : Option (Val × Nat)}
    (rd : Access (readRegions s) g.readable reads) (wr : Access (allowedWrites s) g.writable writes) :
    Granted g s targets (atSite s.rip site reads writes) := by
  refine ⟨⟨site.section s, siteSection s site, ?_⟩, rd, wr, by simp [atSite]⟩
  intro j fit
  change j < site.instruction.len at fit
  rw [site.decoded.2] at fit
  change (site.section s).Contains (site.pc s.rip + BitVec.ofNat 64 j) ∧
    canonical (site.pc s.rip + BitVec.ofNat 64 j) = true ∧ g.executable (site.pc s.rip + BitVec.ofNat 64 j)
  have valid := entry.valid _ (List.mem_append_left _ (List.mem_append_left _ (siteSection s site)))
  have p := siteFits s site
  rw [basedAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside := region_offset _ valid (site.localOffset+j) (by omega)
  exact ⟨inside, grantAt (entry.codeGrant _ (siteSection s site)) inside⟩

private theorem frameRead {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (n : Nat) (pos : 0 < n) (fit : n ≤ 12) :
    Access (readRegions s) g.readable (some (spillAddress s n, 8)) :=
  allowedSpan (r := frame s) (by simp [readRegions]) (fun _ h => slotInside entry pos fit h)
    (fun _ h => grantAt (entry.readGrant _ (by simp)) h)

private theorem frameWrite {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (n : Nat) (pos : 0 < n) (fit : n ≤ 12) :
    Access (allowedWrites s) g.writable (some (spillAddress s n, 8)) :=
  allowedSpan (r := frame s) (by simp [allowedWrites]) (fun _ h => slotInside entry pos fit h)
    (fun _ h => grantAt (entry.writeGrant _ (by simp)) h)

private theorem contextRead {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (off : Nat) (fit : off + 8 ≤ 64) :
    Access (readRegions s) g.readable (some ((context s).base + BitVec.ofNat 64 off, 8)) := by
  apply allowedSpan (r := context s) (by simp [readRegions]) _ (fun _ h => grantAt (entry.readGrant _ (by simp)) h)
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset _ (entry.valid _ (by simp)) _ (by change off + j < 64; omega)

private theorem contextWrite {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) {r : Region} (field : r = socketField s ∨ r = lifecycleField s) :
    Access (allowedWrites s) g.writable (some (r.base, 8)) := by
  have member : r ∈ allowedWrites s := by rcases field with rfl | rfl <;> simp [allowedWrites]
  have size : r.size = 8 := by rcases field with rfl | rfl <;> rfl
  exact allowedSpan member (fun j fit => region_offset _ (fieldsValid entry field) _ (size.symm ▸ fit))
    (fun _ h => grantAt (entry.writeGrant (context s) (by simp)) (subField entry field h))

private theorem namedRead {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (r : Region) (member : r ∈ readRegions s) (size : r.size = 8) :
    Access (readRegions s) g.readable (some (r.base, 8)) := by
  have part : r ∈ codeRegions s ++ importRegions s ++ [frame s, context s, returnSlot s] := by
    rw [List.append_assoc]
    exact List.mem_append_right _ member
  exact allowedSpan member (fun i fit => region_offset _ (entry.valid r part) _ (size.symm ▸ fit))
    (fun _ h => grantAt (entry.readGrant r member) h)

private theorem callGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (name : NativeImport) (homes : List (Fin 32)) :
    ∀ event ∈ publicCall s.rip s.regs.rsp targets name homes
      (match name with | .socket => .closeSocket c.slot | .startup => .cleanup),
      Granted g s targets event := by
  intro event mem
  simp only [publicCall, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h <;> subst event
  · exact siteGrant entry name.site noAccess (frameWrite entry 12 (by decide) (by decide))
  · exact siteGrant entry name.thunk (namedRead entry _ (List.mem_append_left _ (slotRegion s name)) rfl) noAccess
  · refine ⟨?_, frameRead entry 12 (by decide) (by decide), noAccess, ?_⟩
    · cases name
      · obtain ⟨allowed, canon⟩ := entry.targetsExecutable.1 0 (by decide)
        exact ⟨rfl, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using canon,
          by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed⟩
      · obtain ⟨allowed, canon⟩ := entry.targetsExecutable.2.1 0 (by decide)
        exact ⟨rfl, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using canon,
          by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed⟩
    · intro a written
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp written
      have inside := homeWithin entry j
      exact ⟨inside, grantAt (entry.writeGrant _ (by simp)) inside⟩

private theorem publicHandleGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) :
    ∀ e ∈ publicHandle s.rip (context s).base, Granted g s targets e := by
  intro e member
  simp only [publicHandle, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h <;> subst e
  · exact siteGrant entry (wrap 10) (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using contextRead entry 0 (by decide)) noAccess
  · exact siteGrant entry (wrap 11) noAccess noAccess
  · exact siteGrant entry (wrap 12) noAccess noAccess

private theorem publicStartupCheckGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) :
    ∀ e ∈ publicStartupCheck s.rip (context s).base, Granted g s targets e := by
  intro e member
  simp only [publicStartupCheck, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h <;> subst e
  · exact siteGrant entry (wrap 17) (contextRead entry 16 (by decide)) noAccess
  · exact siteGrant entry (wrap 18) noAccess noAccess

private theorem publicSpillGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6) :
    ∀ e ∈ publicSpills s.rip s.regs.rsp n, Granted g s targets e := by
  induction n with
  | zero => simp [publicSpills]
  | succ n ih =>
    intro e member
    simp only [publicSpills, List.mem_append, List.mem_singleton] at member
    rcases member with prior | rfl
    · exact ih (by omega) e prior
    · have shape : publicSpill s.rip s.regs.rsp n =
          atSite s.rip (wrap n (by change n < 36; omega)) none (some (spillAddress s (n+1), 8)) := by
        have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [shape]
      exact siteGrant entry _ noAccess (frameWrite entry (n+1) (by omega) (by omega))

private theorem publicEntryGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) :
    ∀ e ∈ publicEntry s.rip s.regs.rsp (context s).base, Granted g s targets e := by
  intro e member
  simp only [publicEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with spills | h | h | h | h
  · exact publicSpillGrants entry 6 (by decide) e spills
  all_goals subst e
  · exact siteGrant entry (wrap 6) noAccess noAccess
  · exact siteGrant entry (wrap 7) noAccess noAccess
  · exact siteGrant entry (wrap 8) (contextRead entry 16 (by decide)) noAccess
  · exact siteGrant entry (wrap 9) noAccess noAccess

private theorem publicPopGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6) :
    ∀ e ∈ publicPops s.rip s.regs.rsp n, Granted g s targets e := by
  induction n with
  | zero => simp [publicPops]
  | succ n ih =>
    intro e member
    simp only [publicPops, List.mem_append, List.mem_singleton] at member
    rcases member with prior | rfl
    · exact ih (by omega) e prior
    · have shape : (⟨s.rip + BitVec.ofNat 64 offsets[29+n]!, (Discv5.ShellClose.X86_64.MacOS.popInstruction n).len,
          some (s.regs.rsp - BitVec.ofNat 64 (8 * (6-n)), 8), none, [], none⟩ : Observation) =
          atSite s.rip (wrap (29+n) (by change 29+n < 36; omega)) (some (spillAddress s (6-n), 8)) := by
        have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [shape]
      exact siteGrant entry _ (frameRead entry (6-n) (by omega) (by omega)) noAccess

private theorem publicExitGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) :
    ∀ e ∈ publicExit s.rip s.regs.rsp, Granted g s targets e := by
  intro e member
  simp only [publicExit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((h | h) | pops) | h
  · subst e
    exact siteGrant entry (wrap 27) noAccess noAccess
  · subst e
    exact siteGrant entry (wrap 28) noAccess noAccess
  · exact publicPopGrants entry 6 (by decide) e pops
  · subst e
    exact siteGrant entry (wrap 35) (namedRead entry (returnSlot s) (by simp [readRegions]) rfl) noAccess

private theorem publicResultGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (name : NativeImport) :
    ∀ e ∈ publicResult s.rip name, Granted g s targets e := by
  intro e member
  simp only [publicResult, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h <;> subst e <;> exact siteGrant entry _ noAccess noAccess

private theorem publicMarkerGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (life : Lifecycle) :
    ∀ e ∈ publicMarker s.rip (context s).base life, Granted g s targets e := by
  cases life with
  | started => simp [publicMarker]
  | released | socketUnknown =>
    intro e member
    simp only [publicMarker, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h <;> subst e
    · exact siteGrant entry _ noAccess (contextWrite entry (Or.inr rfl))
    · exact siteGrant entry _ noAccess noAccess
  | startupUnknown =>
    intro e member
    simp only [publicMarker, List.mem_singleton] at member
    subst e
    exact siteGrant entry _ noAccess (contextWrite entry (Or.inr rfl))

private theorem publicCleanupGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (status : BitVec 32) (homes : List (Fin 32)) :
    ∀ e ∈ publicCleanup s.rip s.regs.rsp (context s).base targets status homes, Granted g s targets e := by
  intro e member
  simp only [publicCleanup, List.mem_append] at member
  rcases member with ((call | result) | marker) | tail
  · exact callGrants entry .startup homes e call
  · exact publicResultGrants entry .startup e result
  · exact publicMarkerGrants entry _ e marker
  · exact publicExitGrants entry e tail

private theorem publicStartupGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (life : Lifecycle) (status : BitVec 32) (homes : List (Fin 32)) :
    ∀ e ∈ publicStartup s.rip s.regs.rsp (context s).base targets life status homes, Granted g s targets e := by
  intro e member
  simp only [publicStartup, List.mem_append] at member
  rcases member with check | branch
  · exact publicStartupCheckGrants entry e check
  · split at branch
    · exact publicCleanupGrants entry status homes e branch
    · exact publicExitGrants entry e branch

private theorem publicSocketGrants {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (sc uc : BitVec 32) (sh uh : List (Fin 32)) :
    ∀ e ∈ publicSocket s.rip s.regs.rsp (context s).base c.slot targets sc uc sh uh, Granted g s targets e := by
  intro e member
  simp only [publicSocket, List.mem_append] at member
  rcases member with (call | result) | next
  · exact callGrants entry .socket sh e call
  · exact publicResultGrants entry .socket e result
  · split at next
    · simp only [List.mem_append, List.mem_singleton] at next
      rcases next with rfl | startup
      · exact siteGrant entry _ noAccess (contextWrite entry (r := socketField s) (Or.inl rfl))
      · exact publicStartupGrants entry .started uc uh e startup
    · rcases List.mem_append.mp next with marker | tail
      · exact publicMarkerGrants entry .socketUnknown e marker
      · exact publicExitGrants entry e tail

theorem grants {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies} {s final : Cpu}
    {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry g targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.rip = continuation s) :
    ∀ e ∈ trace, Granted g s targets e := by
  rw [(completed entry replay stop).2.2.2, publicExecution]
  intro e member
  rcases List.mem_append.mp member with front | after
  · exact publicEntryGrants entry e front
  · split at after
    · exact publicExitGrants entry e after
    · rcases List.mem_append.mp after with handle | next
      · exact publicHandleGrants entry e handle
      · split at next
        · exact publicStartupGrants entry _ _ _ e next
        · exact publicSocketGrants entry _ _ _ _ e next

end Discv5.ShellClose.X86_64.Windows
