(set-option :timeout 5000)
(assert (not (exists ((x Real)) (= (* x x) 2.0))))
(check-sat)
(get-info :reason-unknown)
