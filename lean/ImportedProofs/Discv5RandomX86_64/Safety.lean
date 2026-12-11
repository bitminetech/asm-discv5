import ImportedProofs.Discv5RandomX86_64.Whole

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Discv5.Reseed.X86_64 (Authorized locals privateStack originalReturn)
open Discv5.Copy.X86_64 (copyBytes)
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000

def ReadSafe (authority : Authority) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ p, ObservedByte e.2.2 false p → canonical p = true ∧ authority.readable p

def AuthorizedTrace (authority : Authority) (events : List Event) : Prop :=
  ∀ e ∈ events, Authorized authority e

theorem read_safe_append {authority left right}
    (a : ReadSafe authority left) (b : ReadSafe authority right) :
    ReadSafe authority (left ++ right) :=
  fun e h => (List.mem_append.mp h).elim (a e) (b e)

theorem read_safe_map_sites {authority base} {sites : List Site}
    (a : ∀ site ∈ sites, ∀ r ∈ site.data, r.write = false →
      ∀ p, DataByte r p → canonical p = true ∧ authority.readable p) :
    ReadSafe authority (sites.map (Site.event base)) := by
  intro e h p atRead
  obtain ⟨site,present,rfl⟩ := List.mem_map.mp h
  obtain ⟨r,listed,read,there⟩ := atRead
  exact a site present r listed read p there

theorem from_read_scope {base sha d authority orig} (entry : Entry base sha d orig authority) (p : Val)
    (grant : (scope base sha orig).shared p ∨ (privateStack orig).Contains p ∨ (countState orig).Contains p) :
    canonical p = true ∧ authority.readable p := by
  refine ⟨entry.baseCanonical p ?_,entry.readable p grant⟩
  rcases grant with shared | stack | count
  · exact Or.inl shared
  · exact Or.inr (Or.inl stack)
  · exact Or.inr (Or.inr (Or.inl count))

theorem tests_read_safe (base : Val) (authority : Authority) :
    ReadSafe authority (tests.map (Site.event base)) := by
  apply read_safe_map_sites
  intro site hs r hr
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> cases hr

theorem init_read_safe (base : Val) (orig : Cpu) (authority : Authority) :
    ReadSafe authority ((prologueSites (locals orig)).map (Site.event base)) := by
  apply read_safe_map_sites
  intro site hs r hr
  simp only [prologueSites,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.mem_cons] at hr <;> subst r <;> intro impossible <;> cases impossible

theorem stage_read_safe {base sha d authority orig} (entry : Entry base sha d orig authority) :
    ReadSafe authority ((stageSites (locals orig) (orig.regs.get .rdi)).map (Site.event base)) := by
  have keyWord (off : Nat) (fits : off + 8 ≤ 32) (p : Val)
      (h : DataByte ⟨false,(keyState orig).base + BitVec.ofNat 64 off,8⟩ p) :=
    from_read_scope entry p (Or.inl (Or.inr (Or.inr (Or.inr
      (Discv5.Reseed.X86_64.access_subregion _ entry.keyValid false off 8 fits p h)))))
  have countWord (p : Val) (h : DataByte ⟨false,(countState orig).base,8⟩ p) :=
    from_read_scope entry p (Or.inr (Or.inr (by
      obtain ⟨i,inside,rfl⟩ := h
      exact caller_region_contains_offset _ entry.countValid i inside)))
  apply read_safe_map_sites
  intro site hs r hr
  simp only [stageSites,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.mem_cons] at hr <;> subst r
  all_goals
    intro flag p h
    first
    | exact countWord p h
    | (apply keyWord 0 (by decide) p; simpa [keyState] using h)
    | (apply keyWord 8 (by decide) p; simpa [keyState,BitVec.add_assoc] using h)
    | (apply keyWord 16 (by decide) p; simpa [keyState,BitVec.add_assoc] using h)
    | (apply keyWord 24 (by decide) p; simpa [keyState,BitVec.add_assoc] using h)
    | cases flag

theorem restore_read_safe {base sha d authority orig} (entry : Entry base sha d orig authority) :
    ReadSafe authority ((restoreSites (locals orig)).map (Site.event base)) := by
  have spillRead (off : Nat) (fits : off + 8 ≤ 152) (p : Val)
      (h : DataByte ⟨false,locals orig + BitVec.ofNat 64 off,8⟩ p) :=
    from_read_scope entry p (Or.inr (Or.inl (stack_access entry false off 8 fits p h)))
  have returnRead (p : Val) (h : DataByte ⟨false,locals orig + 152#64,8⟩ p) := by
    apply from_read_scope entry p
    rw [locals_top] at h
    obtain ⟨i,inside,rfl⟩ := h
    exact Or.inl (Or.inr (Or.inr (Or.inl
      (caller_region_contains_offset (originalReturn orig) entry.returnValid i inside))))
  apply read_safe_map_sites
  intro site hs r hr _ p h
  simp only [restoreSites,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.mem_cons] at hr <;> subst r
  · exact spillRead 104 (by decide) p h
  · exact spillRead 112 (by decide) p h
  · exact spillRead 120 (by decide) p h
  · exact spillRead 128 (by decide) p h
  · exact spillRead 136 (by decide) p h
  · exact spillRead 144 (by decide) p h
  · exact returnRead p h

theorem prefix_read_safe {base sha d authority orig} (entry : Entry base sha d orig authority) :
    ReadSafe authority (iterationPrefix base sha (orig.regs.get .rdi) (locals orig)) := by
  apply read_safe_append (read_safe_append (tests_read_safe base authority) (stage_read_safe entry))
  intro e h p there
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨r,hr,read,_⟩ := there
  simp [Site.event,callSite] at hr
  subst r
  cases read

theorem transfer_read_safe {base sha d authority orig} (entry : Entry base sha d orig authority)
    (consumed n : Nat) :
    ReadSafe authority (publicTransfer base orig consumed n) := by
  unfold publicTransfer
  have clampSafe : ReadSafe authority (clampSites.map (Site.event base)) := by
    apply read_safe_map_sites
    intro site hs r hr
    simp only [clampSites,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hr
  have repSafe : ReadSafe authority (repeatEvents (base + 158#64)
      ((output orig).base + BitVec.ofNat 64 consumed) (locals orig + 64#64) (min n 32)) := by
    intro e h p seen
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,read,there⟩ := seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨j,hj,rfl⟩ := there
      have idJ : j = 0 := by change j < 1 at hj; omega
      subst j
      have fits := List.mem_range.mp hi
      have capped := Nat.min_le_right n 32
      apply from_read_scope entry
      apply Or.inr
      apply Or.inl
      have stackByte := stack_access entry false (64+i) 1 (by omega)
      apply stackByte
      exact ⟨0,by change 0 < 1; decide,by
        change locals orig + BitVec.ofNat 64 64 + BitVec.ofNat 64 i + 0#64 =
          locals orig + BitVec.ofNat 64 (64+i) + 0#64
        rw [BitVec.add_zero,at_offset,BitVec.add_zero]⟩
    · cases read
  apply read_safe_append (read_safe_append (read_safe_append clampSafe repSafe) ?_) ?_
  · intro e h p seen
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨a,ha,_,_⟩ := seen
    cases ha
  · apply read_safe_map_sites
    intro site hs r hr
    simp only [backs,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> cases hr

theorem digest_read_safe {base sha d authority orig} (entry : Entry base sha d orig authority) :
    ReadSafe authority (publicDigest base sha orig) := by
  have loop := init_loop entry
  have shaLoaded := sha_still_loaded entry entry.shaLoaded (fun p off =>
    init_frame entry p (fun h => off (Or.inl h)))
  obtain ⟨_,events,native⟩ := native_sha entry loop.live loop.stackAt loop.statePtr shaLoaded
  unfold publicDigest publicChild
  rw [← native.publicTrace]
  intro e inRun p read
  obtain ⟨a,ha,flag,byte⟩ := read
  simpa [flag] using native.data e inRun a ha p byte

theorem public_reads_safe {base sha d authority orig} (entry : Entry base sha d orig authority) :
    ReadSafe authority (publicTrace base sha orig) := by
  have loop (c n : Nat) : ReadSafe authority (publicLoop base sha orig c n) := by
    induction n using Nat.strong_induction_on generalizing c with
    | h n ih =>
      rw [publicLoop]
      by_cases zero : n = 0
      · simp only [dif_pos zero]
        exact tests_read_safe base authority
      · rw [dif_neg zero]
        exact read_safe_append (prefix_read_safe entry)
          (read_safe_append (digest_read_safe entry) (read_safe_append (transfer_read_safe entry c n)
            (ih _ (Reference.chunk_decreases n (Nat.pos_of_ne_zero zero)) _)))
  exact read_safe_append (init_read_safe base orig authority)
    (read_safe_append (loop 0 (output orig).bytes) (restore_read_safe entry))

theorem Path.authorized {base sha d authority orig s t events}
    (entry : Entry base sha d orig authority) (path : Path base d s events t)
    (owned : Audited (scope base sha orig) events) (reads : ReadSafe authority events) :
    AuthorizedTrace authority events := by
  induction path with
  | nil => intro e h; exact False.elim (List.not_mem_nil h)
  | @cons s t i tail data _ _ _ fetched _ rest ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · refine ⟨?_,reads _ List.mem_cons_self,?_⟩
      · intro p byte
        have code := fetched_byte fetched entry.programValid p byte
        exact ⟨entry.baseCanonical _ (Or.inl (Or.inl code)),entry.executable _ (Or.inl code)⟩
      · intro p byte
        have grant := (owned _ List.mem_cons_self).2.1 p byte
        exact ⟨entry.baseCanonical _ (Or.inr grant),entry.writable _ grant⟩
    · exact ih (fun e h => owned e (List.mem_cons_of_mem _ h))
        (fun e h => reads e (List.mem_cons_of_mem _ h)) e later

theorem Serial.authorized {base sha d authority orig s t events}
    (entry : Entry base sha d orig authority) (run : Serial base sha d orig authority s events t)
    (reads : ReadSafe authority events) :
    AuthorizedTrace authority events := by
  induction run with
  | done => intro e h; exact False.elim (List.not_mem_nil h)
  | localRun p a rest ih =>
    intro e h
    rcases List.mem_append.mp h with here | later
    · exact p.authorized entry a (fun e h => reads e (List.mem_append_left _ h)) e here
    · exact ih (fun e h => reads e (List.mem_append_right _ h)) e later
  | digestRun child a rest ih =>
    intro e h
    rcases List.mem_append.mp h with here | later
    · refine ⟨?_,reads e (List.mem_append_left _ here),?_⟩
      · intro p hp
        exact (child.fetch p ⟨e,here,hp⟩).symm
      · intro p hp
        have grant := (a e here).2.1 p hp
        exact ⟨entry.baseCanonical _ (Or.inr grant),entry.writable _ grant⟩
    · exact ih (fun e h => reads e (List.mem_append_right _ h)) e later

end Discv5.Random.X86_64
