import Proofs.Discv5SetEndpointX86_64PublicRuns

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 200000

theorem known_public_status {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64) (uf : family u = if v6 then 6#64 else 4#64)
    (one : Completed g s t left) (two : Completed h u v right) : t.regs.rax = v.regs.rax := by
  have resultS := (completed_result es one).1
  have resultU := (completed_result eu two).1
  obtain ⟨a,startS,as⟩ := start_exact es v6 sf
  obtain ⟨b,startU,bs⟩ := start_exact eu v6 uf
  obtain ⟨x,firstS,callS,cursorS,ax,nativeS⟩ := first_exact es v6 as
  obtain ⟨y,firstU,callU,cursorU,by',nativeU⟩ := first_exact eu v6 bs
  have address := (after_address_public same.inputs as bs ax by').1
  by_cases zero : port s = 0#64
  · have uz : port u = 0#64 := same.port.symm.trans zero
    rw [one_entry_update v6 sf zero] at resultS
    rw [one_entry_update v6 uf uz] at resultU
    rw [address] at resultS
    exact resultS.trans resultU.symm
  · have unz : port u ≠ 0#64 := by simpa [← same.port] using zero
    have readyS : Discv5.EntrySet.X86_64.Entry g (firstLinked s a v6) := by
      cases v6
      · exact ip4_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
      · exact ip6_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
    have readyU : Discv5.EntrySet.X86_64.Entry h (firstLinked u b v6) := by
      cases v6
      · exact ip4_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
      · exact ip6_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
    have ptrS : (firstLinked s a v6).regs.rdi = s.regs.rdi := by
      cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,as.state]
    have ptrU : (firstLinked u b v6).regs.rdi = u.regs.rdi := by
      cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,bs.state]
    obtain ⟨p,storeS,encS,ps,storeReadyS,storeNativeS⟩ := store_exact es v6 as cursorS ax zero
    obtain ⟨q,storeU,encU,pu,storeReadyU,storeNativeU⟩ := store_exact eu v6 bs cursorU by' unz
    obtain ⟨z,secondS,udpS,zs,nativeSecondS⟩ := udp_call_exact es ax readyS ptrS ps
    obtain ⟨w,secondU,udpU,zu,nativeSecondU⟩ := udp_call_exact eu by' readyU ptrU pu
    have endpoint := after_endpoint_outcome same as bs ax by' ps pu zs zu
    rw [two_entry_update v6 sf zero] at resultS
    rw [two_entry_update v6 uf unz] at resultU
    rw [address,endpoint] at resultS
    exact resultS.trans resultU.symm

theorem same_public_status {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u)
    (one : Completed g s t left) (two : Completed h u v right) : t.regs.rax = v.regs.rax := by
  by_cases f4 : family s = 4#64
  · exact known_public_status es eu same false f4 (same.family.symm.trans f4) one two
  · by_cases f6 : family s = 6#64
    · exact known_public_status es eu same true f6 (same.family.symm.trans f6) one two
    · have u4 : family u ≠ 4#64 := by simpa [← same.family] using f4
      have u6 : family u ≠ 6#64 := by simpa [← same.family] using f6
      have rs := (completed_result es one).1
      have ru := (completed_result eu two).1
      have writesS : requestedEntries s = [] := by simp [requestedEntries,f4,f6]
      have writesU : requestedEntries u = [] := by simp [requestedEntries,u4,u6]
      rw [writesS] at rs
      rw [writesU] at ru
      change t.regs.rax = 0#64 at rs
      change v.regs.rax = 0#64 at ru
      exact rs.trans ru.symm

end Discv5.SetEndpoint.X86_64
